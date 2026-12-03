import MajdaGradientBlowup.Proofs.Sobolev69EnergyData

/-! Compact coefficient bounds in the Sobolev energy remark. The analytical
input is the operator bound for multiplication by a bounded matrix in L². -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

def CitedL2MultiplierNorm : Prop :=
  ∀ (m : ℕ) (M : ℝ → StateMatrix m) (P : L2Operator m),
    MatrixL2Pairing M P → ∀ B : ℝ, 0 ≤ B →
    (∀ x i j, |M x i j| ≤ B) → ‖P‖ ≤ (m : ℝ) * B

theorem lifetime_is_neighborhood {Tstar : WithTop ℝ} {t : ℝ}
    (ht : t ∈ lifetime Tstar) : lifetime Tstar ∈ 𝓝[Ici 0] t := by
  cases Tstar using WithTop.recTopCoe with
  | top =>
    have heq : lifetime (⊤ : WithTop ℝ) = Ici 0 := by
      ext s
      simp [lifetime]
    rw [heq]
    exact self_mem_nhdsWithin
  | coe T =>
    have heq : lifetime (T : WithTop ℝ) = Ici 0 ∩ Iio T := by
      ext s
      simp [lifetime]
    rw [heq]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds (WithTop.coe_lt_coe.mp ht.2))

theorem slice_time_derivative {m k : ℕ} {G : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {Tstar : WithTop ℝ}
    (hu : SobolevLifetime G A φ u J k Tstar) {t : ℝ} (ht : t ∈ lifetime Tstar) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ u s x) (-(A (u t x)).mulVec (deriv (u t) x)) (Ici 0) t :=
  (hu.2.2.1 t ht x).2.mono_of_mem_nhdsWithin (lifetime_is_neighborhood ht)

theorem slice_space_derivative {m k : ℕ} {G : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {Tstar : WithTop ℝ}
    (hu : SobolevLifetime G A φ u J k Tstar) {t : ℝ} (ht : t ∈ lifetime Tstar) (x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x := by
  have hc : ContDiffOn ℝ 1 (u t) univ := hu.1.comp
    (show ContDiffOn ℝ 1 (fun y : ℝ ↦ (t,y)) univ by fun_prop)
    (fun _ _ ↦ ⟨ht,trivial⟩)
  exact ((contDiffOn_univ.mp hc).differentiable (by simp) x).hasDerivAt

private theorem compact_entry_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : Set (State m)} (hK : IsCompact K) {M : State m → Fin m → Fin m → E}
    (hM : ∀ i j, ContinuousOn (fun U ↦ M U i j) K) :
    ∃ C ≥ 0, ∀ U ∈ K, ∀ i j, ‖M U i j‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun U (ij : Fin m × Fin m) ↦ M U ij.1 ij.2) K from
      continuousOn_pi.mpr (fun ij ↦ hM ij.1 ij.2))
  exact ⟨max C 0,le_max_right _ _,fun U hU i j ↦
    (norm_le_pi_norm _ (i,j)).trans ((hC U hU).trans (le_max_left _ _))⟩

theorem smooth_weighted_transport {m : ℕ} {G : Set (State m)} {A S : CoeffField m}
    (hcoef : SymmetricCoefficients G A S) :
    smoothCoefficientsOn (fun U ↦ S U * A U) G := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun l _ ↦ (hcoef.2.2.1 i l).mul (hcoef.2.1 l j))

/-- Evaluate the chain rule at a time of the actual solution. The constants
come from compact bounds on S, DS and D(SA), independent of the selected slab. -/
theorem compact_symmetrizer_bounds (hL2 : CitedL2MultiplierNorm)
    {m : ℕ} {G K : Set (State m)} {A S : CoeffField m}
    (hcoef : SymmetricCoefficients G A S) (hK : IsCompact K) (hKG : K ⊆ G) :
    ∃ C ≥ 0, ∀ {k : ℕ} {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m}
      {Tstar : WithTop ℝ} {a b : ℝ} (P : SobolevEnergySlab k A S u J a b),
      SobolevLifetime G A φ u J k Tstar →
      ∀ t ∈ Icc a b, t ∈ lifetime Tstar → (∀ x, u t x ∈ K) →
      (∃ B : ℝ, ∀ x y,
        ‖deriv (u t) x‖ + ‖derivWithin (fun s ↦ u s y) (Ici 0) t‖ ≤ B) →
      ‖P.sOp t‖ ≤ C ∧ ‖P.stOp t + P.bxOp t‖ ≤ C * (spatialSup u t + temporalSup u t) := by
  let W : CoeffField m := fun U ↦ S U * A U
  have hW : smoothCoefficientsOn W G := smooth_weighted_transport hcoef
  obtain ⟨C₀,h₀,hS⟩ := compact_entry_bound hK
    (M := fun U i j ↦ S U i j) (fun i j ↦ (hcoef.2.2.1 i j).continuousOn.mono hKG)
  obtain ⟨C₁,h₁,hDS⟩ := compact_entry_bound hK
    (M := fun U i j ↦ fderiv ℝ (fun V ↦ S V i j) U)
    (fun i j ↦ ((hcoef.2.2.1 i j).continuousOn_fderiv_of_isOpen hcoef.1 (by simp)).mono hKG)
  obtain ⟨C₂,h₂,hDW⟩ := compact_entry_bound hK
    (M := fun U i j ↦ fderiv ℝ (fun V ↦ W V i j) U)
    (fun i j ↦ ((hW i j).continuousOn_fderiv_of_isOpen hcoef.1 (by simp)).mono hKG)
  let C := (m : ℝ)*(C₀+C₁+C₂)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro k φ u J Tstar a b P hu t htab ht hU hfirst
  obtain ⟨B,hB⟩ := hfirst
  have hux (x : ℝ) : ‖deriv (u t) x‖ ≤ spatialSup u t :=
    le_ciSup ⟨B,fun y ⟨z,hz⟩ ↦ hz ▸
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hB z 0)⟩ x
  have hut (x : ℝ) : ‖derivWithin (fun s ↦ u s x) (Ici 0) t‖ ≤ temporalSup u t :=
    le_ciSup ⟨B,fun y ⟨z,hz⟩ ↦ hz ▸
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hB 0 z)⟩ x
  have hx₀ : 0 ≤ spatialSup u t := (norm_nonneg _).trans (hux 0)
  have ht₀ : 0 ≤ temporalSup u t := (norm_nonneg _).trans (hut 0)
  have hSop := hL2 m _ _ (P.s_pair t htab) C₀ h₀
    (fun x i j ↦ hS (u t x) (hU x) i j)
  have hSt (x : ℝ) (i j : Fin m) : |weightTimeDeriv S u t x i j| ≤ C₁*temporalSup u t := by
    have hdiff := ((hcoef.2.2.1 i j).differentiableOn (by simp)
      (u t x) (hKG (hU x))).differentiableAt (hcoef.1.mem_nhds (hKG (hU x)))
    have hd := slice_time_derivative hu ht x
    have hd' := hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
    have hchain := hdiff.hasFDerivAt.comp_hasDerivWithinAt t hd'
    have heq : derivWithin (fun s ↦ S (u s x) i j) (Ici 0) t =
        (fderiv ℝ (fun U ↦ S U i j) (u t x)) (derivWithin (fun s ↦ u s x) (Ici 0) t) :=
      hchain.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    change |derivWithin (fun s ↦ S (u s x) i j) (Ici 0) t| ≤ _
    rw [heq]
    exact ((fderiv ℝ (fun U ↦ S U i j) (u t x)).le_opNorm _).trans
      (mul_le_mul (hDS _ (hU x) i j) (hut x) (norm_nonneg _) h₁)
  have hBx (x : ℝ) (i j : Fin m) :
      |matrixSpaceDeriv (fun y ↦ W (u t y)) x i j| ≤ C₂*spatialSup u t := by
    have hdiff := ((hW i j).differentiableOn (by simp)
      (u t x) (hKG (hU x))).differentiableAt (hcoef.1.mem_nhds (hKG (hU x)))
    have hchain := hdiff.hasFDerivAt.comp_hasDerivAt x (slice_space_derivative hu ht x)
    have heq : deriv (fun y ↦ W (u t y) i j) x =
        (fderiv ℝ (fun U ↦ W U i j) (u t x)) (deriv (u t) x) := hchain.deriv
    change |deriv (fun y ↦ W (u t y) i j) x| ≤ _
    rw [heq]
    exact ((fderiv ℝ (fun U ↦ W U i j) (u t x)).le_opNorm _).trans
      (mul_le_mul (hDW _ (hU x) i j) (hux x) (norm_nonneg _) h₂)
  have hSbound := hL2 m _ _ (P.st_pair t htab) (C₁*temporalSup u t) (by positivity) hSt
  have hBbound := hL2 m _ _ (P.bx_pair t htab) (C₂*spatialSup u t) (by positivity) hBx
  refine ⟨hSop.trans (by dsimp [C]; gcongr <;> linarith),?_⟩
  calc
    _ ≤ (m : ℝ)*(C₁*temporalSup u t) + (m : ℝ)*(C₂*spatialSup u t) :=
      (norm_add_le _ _).trans (add_le_add hSbound hBbound)
    _ ≤ C * (spatialSup u t + temporalSup u t) := by
      dsimp [C]
      have hm : 0 ≤ (m : ℝ) := by positivity
      have hpos := mul_nonneg hm (add_nonneg (mul_nonneg h₀ (add_nonneg hx₀ ht₀))
        (add_nonneg (mul_nonneg h₁ hx₀) (mul_nonneg h₂ ht₀)))
      nlinarith only [hpos]

/-- Uniform entrywise bounds for Aₓ on the same compact time slab. -/
theorem compact_transport_spatial_bound {m k : ℕ} {G K : Set (State m)}
    {A S : CoeffField m} {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m}
    {Tstar : WithTop ℝ} {a b : ℝ} (hcoef : SymmetricCoefficients G A S)
    (hu : SobolevLifetime G A φ u J k Tstar) (hsub : Icc a b ⊆ lifetime Tstar)
    (hK : IsCompact K) (hKG : K ⊆ G) (hU : ∀ t ∈ Icc a b, ∀ x, u t x ∈ K)
    (hUx : ∃ B ≥ 0, ∀ t ∈ Icc a b, ∀ x, ‖deriv (u t) x‖ ≤ B) :
    ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x i j,
      |matrixSpaceDeriv (fun y ↦ A (u t y)) x i j| ≤ L := by
  obtain ⟨C,hC,hDA⟩ := compact_entry_bound hK
    (M := fun U i j ↦ fderiv ℝ (fun V ↦ A V i j) U)
    (fun i j ↦ ((hcoef.2.1 i j).continuousOn_fderiv_of_isOpen hcoef.1 (by simp)).mono hKG)
  obtain ⟨B,hB,hD⟩ := hUx
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro t ht x i j
  have hdiff := ((hcoef.2.1 i j).differentiableOn (by simp)
    (u t x) (hKG (hU t ht x))).differentiableAt (hcoef.1.mem_nhds (hKG (hU t ht x)))
  have hchain := hdiff.hasFDerivAt.comp_hasDerivAt x (slice_space_derivative hu (hsub ht) x)
  have heq : deriv (fun y ↦ A (u t y) i j) x =
      (fderiv ℝ (fun U ↦ A U i j) (u t x)) (deriv (u t) x) := hchain.deriv
  change |deriv (fun y ↦ A (u t y) i j) x| ≤ _
  rw [heq]
  exact ((fderiv ℝ (fun U ↦ A U i j) (u t x)).le_opNorm _).trans
    (mul_le_mul (hDA _ (hU t ht x) i j) (hD t ht x) (norm_nonneg _) hC)

end MajdaGradientBlowup.Proofs.PaperRoute
