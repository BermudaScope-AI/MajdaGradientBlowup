import MajdaGradientBlowup.CharacteristicEstimates
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Integrability of the exterior supremum in (R73), on the same time interval
and the same moving exterior as the manuscript. -/
noncomputable section
open MajdaGradientBlowup Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace MajdaGradientBlowup.Proofs.PaperRoute.ExteriorSup

abbrev Profiles := MajdaGradientBlowup.CharacteristicEstimates.Profiles

def outside (t : ℝ) : Set ℝ := {x | 3+t < |x|}

def m (p : Profiles) (t : ℝ) : ℝ := sSup ((fun x ↦ ‖p t x‖) '' outside t)

private theorem outside_nonempty (t : ℝ) : (outside t).Nonempty := by
  refine ⟨|3+t|+1, ?_⟩
  change 3+t < abs (|3+t|+1)
  rw [abs_of_nonneg (by positivity)]
  linarith only [le_abs_self (3+t)]

private theorem bounded (p : Profiles) (t : ℝ) :
    BddAbove ((fun x ↦ ‖p t x‖) '' outside t) := by
  refine ⟨‖p t‖, ?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (p t).norm_coe_le_norm x

theorem value_le (p : Profiles) {t x : ℝ} (h : 3+t < |x|) : ‖p t x‖ ≤ m p t :=
  le_csSup (bounded p t) (mem_image_of_mem _ h)

theorem nonneg (p : Profiles) (t : ℝ) : 0 ≤ m p t := by
  obtain ⟨x,hx⟩ := outside_nonempty t
  exact (norm_nonneg _).trans (value_le p hx)

theorem le_full_norm (p : Profiles) (t : ℝ) : m p t ≤ ‖p t‖ := by
  apply csSup_le ((outside_nonempty t).image _)
  rintro _ ⟨x,_,rfl⟩
  exact (p t).norm_coe_le_norm x

private theorem semicontinuous_on_subtype {p : Profiles} {T : ℝ}
    (hc : ContinuousOn p (Icc 0 T)) :
    LowerSemicontinuous (fun t : Icc 0 T ↦ m p t.val) := by
  rw [lowerSemicontinuous_iff]
  intro t a ha
  obtain ⟨_,⟨x,hx,rfl⟩,hax⟩ := exists_lt_of_lt_csSup ((outside_nonempty t.val).image _) ha
  have hcval : Continuous (fun s : Icc 0 T ↦ p s.val x) :=
    continuous_eval.comp ((continuousOn_iff_continuous_restrict.mp hc).prodMk continuous_const)
  have hsx : Continuous (fun s : Icc 0 T ↦ (3:ℝ)+s.val) :=
    continuous_const.add continuous_subtype_val
  have hsmall : ∀ᶠ s : Icc 0 T in 𝓝 t, 3+s.val < |x| :=
    hsx.continuousAt.eventually (eventually_lt_nhds hx)
  have hlarge : ∀ᶠ s : Icc 0 T in 𝓝 t, a < ‖p s.val x‖ :=
    hcval.norm.continuousAt.eventually (eventually_gt_nhds hax)
  filter_upwards [hsmall,hlarge] with s hs hs'
  exact hs'.trans_le (value_le p hs)

theorem integrable_on_window {p : Profiles} {T B : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn p (Icc 0 T)) (hB : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ B) :
    IntervalIntegrable (m p) volume 0 T := by
  have hmeas : AEMeasurable (m p) (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
      (semicontinuous_on_subtype hc).measurable.aemeasurable
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) T)) := inferInstance
  have hbdd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖m p t‖ ≤ B := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (nonneg p t)]
      exact (le_full_norm p t).trans (hB t ht)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (Integrable.of_bound hmeas.aestronglyMeasurable B hbdd)

end MajdaGradientBlowup.Proofs.PaperRoute.ExteriorSup
