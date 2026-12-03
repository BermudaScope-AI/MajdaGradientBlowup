import MajdaGradientBlowup.Proofs.ConePaperRoute

/-! Closed-strip uniqueness for the explicit counterexample: the Section 8 application of
the general backward-cone argument in Lemma 2.5. -/
noncomputable section
open Set MajdaGradientBlowup
namespace MajdaGradientBlowup.Proofs.ConeEnergy

theorem physical_unique {u v : Field 3} {φ : ℝ → V} {T : ℝ}
    (hu : MajdaGradientBlowup.Proofs.C1SolutionOn univ flux φ u (Icc 0 T))
    (hv : MajdaGradientBlowup.Proofs.C1SolutionOn univ flux φ v (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  rcases lt_or_ge 0 T with hT | hT
  · exact physical_unique_via_lemma25 hT hu hv
  · intro t ht x
    have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    rw [ht0,hu.2.1,hv.2.1]

end MajdaGradientBlowup.Proofs.ConeEnergy
