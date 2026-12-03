import MajdaGradientBlowup.Proofs.Sobolev69WeakCalculus

/-! The analytical inputs to the Sobolev-energy remark. The Moser estimate
is a spatial statement requiring genuine weak derivatives on that slice.
Its ingredients are Majda, Proposition 2.1(B) at the top order, and the
composition bound obtained by the chain rule, the Gagliardo–Nirenberg
inequality (Nirenberg 1959, §2) and Hölder (Moser 1966, §2).
The weak convolution and kernel tools can be obtained from Friedrichs
1944, §§2–3, and linear L² integration. -/

noncomputable section
open MajdaGradientBlowup Set
open scoped ContDiff

namespace MajdaGradientBlowup.Proofs.PaperRoute

def CitedSpatialTameCommutator : Prop :=
  ∀ (m k : ℕ) (G K : Set (State m)) (A : CoeffField m),
    IsOpen G → IsCompact K → K ⊆ G → smoothCoefficientsOn A G → 2 ≤ k →
    ∃ C ≥ 0, ∀ (v : ℝ → State m) (J₀ : SobolevJets.JetFamily m),
      ContDiff ℝ 1 v → (∀ x, v x ∈ K) →
      SobolevJets.WeakJetFamilyOn (fun _ ↦ v) J₀ k {0} →
      (∃ B : ℝ, ∀ x, ‖deriv v x‖ ≤ B) →
      ∀ j ≤ k, ∀ R : L2Vector m, WeakDifferentiatedForcing A (fun _ ↦ v) J₀ j 0 R →
      ‖R‖ ≤ C * (⨆ x, ‖deriv v x‖) * normHk J₀ k 0

/-- The slab input consists of linear L² representations, Sobolev
regularity of test pairings and the spatial commutator representative.
The transport equation for the mollified jets, its uniform commutator
bound, and the compact coefficient bounds are derived in Lean. -/
structure CitedSobolevEnergyTools : Prop where
  slab_calculus : ∀ (m : ℕ) (G : Set (State m)) (A S : CoeffField m),
    SymmetricCoefficients G A S → ∀ k : ℕ, 2 ≤ k →
    ∀ (φ : ℝ → State m) (u : Field m) (J : SobolevJets.JetFamily m) (Tstar : WithTop ℝ),
    SobolevLifetime G A φ u J k Tstar →
    ∀ a b : ℝ, a < b → Icc a b ⊆ lifetime Tstar →
      (∃ K : Set (State m), IsCompact K ∧ K ⊆ G ∧ ∀ t ∈ Icc a b, ∀ x, u t x ∈ K) →
      Nonempty (SobolevEnergySlab k A S u J a b)
  weak_convolution : CitedWeakConvolution
  kernel_tools : CitedL2KernelTools
  multiplier_norm : CitedL2MultiplierNorm
  spatial_tame : CitedSpatialTameCommutator

/-- Apply the spatial theorem only after restricting the genuine Sobolev
solution and its weak derivatives to the chosen time slice. -/
theorem tame_forcing_on_lifetime (hMoser : CitedSpatialTameCommutator)
    {m k : ℕ} {G K : Set (State m)} {A S : CoeffField m}
    (hcoef : SymmetricCoefficients G A S) (hk : 2 ≤ k)
    (hK : IsCompact K) (hKG : K ⊆ G) :
    ∃ C ≥ 0, ∀ {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m}
      {Tstar : WithTop ℝ} {a b : ℝ} (P : SobolevEnergySlab k A S u J a b),
      SobolevLifetime G A φ u J k Tstar →
      ∀ t ∈ Icc a b, t ∈ lifetime Tstar → (∀ x, u t x ∈ K) →
      (∃ B : ℝ, ∀ x y,
        ‖deriv (u t) x‖ + ‖derivWithin (fun s ↦ u s y) (Ici 0) t‖ ≤ B) →
      ∀ j ≤ k, ‖P.forcing j t‖ ≤ C * spatialSup u t * normHk J k t := by
  obtain ⟨C,hC,hTame⟩ := hMoser m k G K A hcoef.1 hK hKG hcoef.2.1 hk
  refine ⟨C,hC,?_⟩
  intro φ u J Tstar a b P hu t htab ht hU hfirst j hj
  let J₀ : SobolevJets.JetFamily m := fun l _ ↦ J l t
  have hw := hu.2.2.2.1
  have hJ : SobolevJets.WeakJetFamilyOn (fun _ ↦ u t) J₀ k {0} :=
    ⟨fun _ _ ↦ hw.1 t ht,fun _ _ ↦ hw.2.1 t ht,fun _ _ ↦ hw.2.2 t ht⟩
  have hcd : ContDiff ℝ 1 (u t) := contDiffOn_univ.mp (hu.1.comp
    (show ContDiffOn ℝ 1 (fun x : ℝ ↦ (t,x)) univ by fun_prop)
    (fun _ _ ↦ ⟨ht,trivial⟩))
  obtain ⟨B,hB⟩ := hfirst
  exact hTame (u t) J₀ hcd hU hJ ⟨B,fun x ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hB x 0)⟩
    j hj (P.forcing j t) (P.weak_forcing j hj t htab)

end MajdaGradientBlowup.Proofs.PaperRoute
