import MajdaGradientBlowup.Proofs.HigherSelected

/-! Section 6.8 uses the same open cover as the classical gluing proof,
applying joint smoothness of each single packet from §6.6. -/
noncomputable section
open MajdaGradientBlowup Set Filter
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs.Higher

/-- Joint spacetime C∞ relative to the half-open strip. -/
def JointSmoothOnWindow (u : Field 3) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ u z.1 z.2) (Window 1)

/-- The open-cover step of Proposition 6.38, conditional on the joint
single-packet regularity established in Lemma 6.31 of the paper. -/
theorem smooth_gluing (P : PaperRoute.SelectedLocalPackets)
    (hSmooth : ∀ k, ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ ↦ PaperRoute.selectedField P k z.1 z.2) (Icc 0 (scale k) ×ˢ univ)) :
    JointSmoothOnWindow (packedTime (PaperRoute.selectedField P)) := by
  intro z hz
  let w (k : ℕ) (y : ℝ × ℝ) :=
    PaperRoute.selectedField P k (scale k*y.1) (scale k*(y.2-center k))
  have hTime (k : ℕ) (y : TracedCones.Strip) : InTime k (scale k*y.val.1) :=
    ⟨mul_nonneg (Datum.actual_scale_pos k).le y.property.1.1,
      mul_le_of_le_one_right (Datum.actual_scale_pos k).le y.property.1.2.le⟩
  have hz0 (k : ℕ) (y : TracedCones.Strip) (h : y ∉ TracedCones.cone k) : w k y.val = 0 := by
    apply ((PaperRoute.selected_member_bounds P) k _ (hTime k y) _).2.2
    exact lt_of_not_ge (fun he ↦ h (TracedCones.cone_mem_of_scaled he))
  rcases TracedCones.relative_sum_cases w hz0 z hz with ⟨k,hk⟩ | hzero
  · let φ : ℝ × ℝ → ℝ × ℝ := fun a ↦ (scale k*a.1, scale k*(a.2-center k))
    have hφ : ContDiff ℝ ∞ φ := by dsimp [φ]; fun_prop
    have hMaps : MapsTo φ (Window 1) (Icc 0 (scale k) ×ˢ (univ : Set ℝ)) :=
      fun a ha ↦ ⟨hTime k ⟨a,ha⟩,trivial⟩
    exact (((hSmooth k).comp hφ.contDiffOn hMaps) z hz).congr_of_eventuallyEq_of_mem hk hz
  · exact (contDiffOn_const (c := (0:V)) z hz).congr_of_eventuallyEq_of_mem hzero hz

end MajdaGradientBlowup.Proofs.Higher
