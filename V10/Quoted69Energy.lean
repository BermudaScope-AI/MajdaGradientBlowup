import V10.QuotedTheorem69
import V10.RegularPacket
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! Applications of the energy comparison, differential inequality, and continuation
alternative of Theorem 6.9 to its own physical solution and Sobolev derivatives. -/

noncomputable section
open MajdaLi Set MeasureTheory
open scoped Topology

namespace V10.PaperRoute

/-- The energy field of the local packet, on the part of the actual lifespan used
by the bootstrap. The constants `a` and `C` come from the same quoted conclusion. -/
theorem energy_bounds_from_quote {S ε τ a b C T₁ : ℝ} {k : ℕ}
    (Q : Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux) Geometry.symmetrizer
      k (packetDatum ε) T₁ a b C)
    (hwindow : Ico 0 τ ⊆ lifetime Q.Tstar) (ha : 0 < a) (hC : 0 ≤ C)
    (hrange : ∀ t ∈ Ico 0 (min τ S), ∀ x, Q.u t x ∈ KS)
    (hfirst : ∀ t ∈ Ico 0 (min τ S), ∀ x, ‖deriv (Q.u t) x‖ ≤ 768 / (1-S) ∧
      ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖ ≤ 768 / (1-S)) :
    ∃ a CK : ℝ, 0 < a ∧ 0 ≤ CK ∧
      (∀ t ∈ Ico 0 (min τ S), a * SobolevContinuation.sobolevSq Q.J k t ≤
        SobolevContinuation.symEnergy Q.u Q.J k t) ∧
      ContinuousOn (SobolevContinuation.symEnergy Q.u Q.J k) (Ico 0 (min τ S)) ∧
      (∀ t ∈ Ico 0 (min τ S), ∃ d,
        HasDerivWithinAt (SobolevContinuation.symEnergy Q.u Q.J k) d (Ici t) t ∧
        d ≤ CK * (1 + 1536/(1-S))^2 * (1 + SobolevContinuation.symEnergy Q.u Q.J k t)) := by
  let E := SobolevContinuation.symEnergy Q.u Q.J k
  let M₁ : ℝ := 768 / (1-S)
  have hlife : Ico 0 (min τ S) ⊆ lifetime Q.Tstar := fun _ ht ↦
    hwindow ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hK (t : ℝ) (ht : t ∈ Ico 0 (min τ S)) (x : ℝ) : Q.u t x ∈ PaperFrozen.K :=
    PaperFrozen.Khalf_subset (hrange t ht x)
  have hd : ∀ t ∈ Ico 0 (min τ S), ∃ d, HasDerivWithinAt E d (Ici 0) t ∧
      d ≤ C * (1 + (⨆ x : ℝ, ‖deriv (Q.u t) x‖) +
        (⨆ x : ℝ, ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖))^2 * (1+E t) := by
    apply Q.energy_inequality (Ico 0 (min τ S)) inferInstance hlife hK
    exact ⟨M₁+M₁, fun t ht x y ↦ add_le_add (hfirst t ht x).1 (hfirst t ht y).2⟩
  have hcomp (t : ℝ) (ht : t ∈ Ico 0 (min τ S)) :
      a * SobolevContinuation.sobolevSq Q.J k t ≤ E t :=
    (comparison_from_quote Q (hlife ht) (hK t ht)).1
  refine ⟨a,C,ha,hC,hcomp,?_,?_⟩
  · intro t ht
    obtain ⟨d, hder, _⟩ := hd t ht
    exact hder.continuousWithinAt.mono (fun _ ht' ↦ ht'.1)
  · intro t ht
    obtain ⟨d,hder,hbound⟩ := hd t ht
    let Dₓ := ⨆ x : ℝ, ‖deriv (Q.u t) x‖
    let Dₜ := ⨆ x : ℝ, ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖
    have h₁ : Dₓ ≤ M₁ := ciSup_le (fun x ↦ (hfirst t ht x).1)
    have h₂ : Dₜ ≤ M₁ := ciSup_le (fun x ↦ (hfirst t ht x).2)
    have h₁₀ : 0 ≤ Dₓ := (norm_nonneg _).trans
      (le_ciSup ⟨M₁, range_subset_iff.mpr (fun x ↦ (hfirst t ht x).1)⟩ 0)
    have h₂₀ : 0 ≤ Dₜ := (norm_nonneg _).trans
      (le_ciSup ⟨M₁, range_subset_iff.mpr (fun x ↦ (hfirst t ht x).2)⟩ 0)
    have hspan : 1 + Dₓ + Dₜ ≤ 1 + 1536/(1-S) := calc
      _ ≤ 1 + M₁ + M₁ := by linarith only [h₁,h₂]
      _ = _ := by dsimp [M₁]; ring
    have hnorm : 0 ≤ SobolevContinuation.sobolevSq Q.J k t := by
      change 0 ≤ SobolevJets.squaredNormOfFamily Q.J k t
      rw [← square_normHk]
      exact sq_nonneg _
    have hE : 0 ≤ E t := (mul_nonneg ha.le hnorm).trans (hcomp t ht)
    refine ⟨d,hder.mono (fun _ hs ↦ ht.1.trans hs),hbound.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hspan 2) hC)
      (by positivity)

/-- If the chosen horizon stops before `S`, it is the finite maximal lifetime.
The compact-range branch then gives unbounded squared Sobolev norm for the same
solution. A window cut from an infinite lifetime has `S < τ`. -/
theorem ct_bound_from_quote {S ε τ a b C T₁ : ℝ} {k : ℕ}
    (Q : Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux) Geometry.symmetrizer
      k (packetDatum ε) T₁ a b C)
    (hfinite : τ ≤ S → Q.Tstar = (τ : WithTop ℝ)) (hstop : τ ≤ S)
    (hrange : ∀ t ∈ Ico 0 τ, ∀ x, Q.u t x ∈ KS) :
    ∀ B : ℝ, ∃ t ∈ Ico 0 τ, B < SobolevContinuation.sobolevSq Q.J k t := by
  have hT := hfinite hstop
  have hτ : 0 < τ := by
    have hlocal := Q.in_lifetime
    rw [hT, WithTop.coe_lt_coe] at hlocal
    exact Q.local_pos.trans hlocal
  have hK (t : ℝ) (ht : t ∈ Ico 0 τ) (x : ℝ) : Q.u t x ∈ PaperFrozen.K :=
    PaperFrozen.Khalf_subset (hrange t ht x)
  intro B
  obtain ⟨t, ht, hlarge⟩ := contained_continuation_from_quote Q hT PaperFrozen.K_compact
    (subset_univ _) hK (Real.sqrt (max B 0)) 0 ⟨le_rfl,hτ⟩
  have hsquared := pow_lt_pow_left₀ hlarge (Real.sqrt_nonneg (max B 0)) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (le_max_right B 0), square_normHk] at hsquared
  exact ⟨t, ⟨ht.1.le,ht.2⟩, (le_max_left B 0).trans_lt hsquared⟩

/-- Pointwise upper bound obtained from the factorization `S = LᵀL` and the
paper's bound on the left eigenframe. -/
private theorem symmetrizer_integrand_bound (U v : V) :
    ‖dotProduct v ((Geometry.symmetrizer U).mulVec v)‖ ≤ 108 * ‖v‖ ^ 2 := by
  let Y := Geometry.chartEquiv.symm U
  let L := (Geometry.coeff Y).L
  let w := L.mulVec v
  have hf : dotProduct v ((Geometry.symmetrizer U).mulVec v) = ∑ i : Fin 3, (w i)^2 := by
    change dotProduct v ((L.transpose * L).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    simp only [dotProduct, pow_two, w]
  rw [hf, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hrow (i : Fin 3) : (w i)^2 ≤ (6*‖v‖)^2 := by
    have hi : |w i| ≤ 6*‖v‖ := (norm_le_pi_norm w i).trans (Bounds.left_bound Y v)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc
    _ ≤ ∑ _i : Fin 3, (6*‖v‖)^2 := Finset.sum_le_sum (fun i _ ↦ hrow i)
    _ = _ := by simp only [Fin.sum_univ_three]; ring

/-- Both integrands exist on any subwindow of the cited solution. The coefficient
function is continuous, and the weak derivatives on each slice lie in L². -/
theorem integrands_from_quote {ε a b C T₁ : ℝ} {k : ℕ}
    (Q : Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux) Geometry.symmetrizer
      k (packetDatum ε) T₁ a b C) {I : Set ℝ} (hwindow : I ⊆ lifetime Q.Tstar) :
    SobolevContinuation.RegularEnergyIntegrands Q.u Q.J k I := by
  have h := Q.maximal_solution
  change quasilinearSobolevOn univ (jacMatrix flux) (packetDatum ε) Q.u Q.J k
    (lifetime Q.Tstar) at h
  have weak := h.2.2.2.1
  refine ⟨⟨fun t ht ↦ weak.1 t (hwindow ht),
    fun t ht ↦ weak.2.1 t (hwindow ht), fun t ht ↦ weak.2.2 t (hwindow ht)⟩, ?_⟩
  intro t ht j hj
  have hLp (i : Fin 3) := weak.2.1 t (hwindow ht) j hj i
  have hu : Continuous (Q.u t) := continuousOn_univ.mp
    (h.1.continuousOn.comp (show ContinuousOn (fun x : ℝ ↦ (t,x)) univ by fun_prop)
      (fun _ _ ↦ ⟨hwindow ht,trivial⟩))
  have hv : MemLp (Q.J j t) 2 volume := memLp_pi_iff.mpr hLp
  refine ⟨integrable_finsetSum Finset.univ (fun i _ ↦ (hLp i).integrable_sq),?_⟩
  apply (hv.norm.integrable_sq.const_mul (108 : ℝ)).mono'
  · change AEStronglyMeasurable (fun x ↦ ∑ i : Fin 3, Q.J j t x i *
      (∑ z : Fin 3, Geometry.symmetrizer (Q.u t x) i z * Q.J j t x z)) volume
    apply Finset.univ.aestronglyMeasurable_fun_sum
    intro i _
    apply (hLp i).aestronglyMeasurable.mul
    apply Finset.univ.aestronglyMeasurable_fun_sum
    intro z _
    exact (((Geometry.symmetrizer_statement.1 i z).continuous.comp hu).aestronglyMeasurable).mul
      (hLp z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x ↦ symmetrizer_integrand_bound _ _)

end V10.PaperRoute
