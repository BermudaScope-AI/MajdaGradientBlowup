import MajdaGradientBlowup.Proofs.SobolevDatum
import Mathlib.Analysis.Real.Pi.Bounds

/-! The manuscript cutoff and the localized second-derivative mass in (j10). -/

noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup
open scoped Topology ContDiff Interval BigOperators

namespace MajdaGradientBlowup.Proofs.SobolevDatum

theorem translated_cutoff_compact (y : ℝ) : HasCompactSupport (fun x ↦ cutoff (x-y)) := by
  refine HasCompactSupport.intro' (isCompact_Icc (a := y-3) (b := y+3)) isClosed_Icc ?_
  intro x hx
  apply Datum.cutoff_vanishes
  by_contra! h
  apply hx
  have ha := abs_lt.mp h
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem datum_not_mem_paper_H2ul : ¬MemH2ul cutoff datum := by
  apply not_memH2ul Datum.cutoff_smooth
  · simpa using translated_cutoff_compact 0
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with x hx
    have h : |x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact Datum.cutoff_plateau h.le

private theorem actual_period_lt_one (k : ℕ) : period k < 1 := by
  have hs := Datum.actual_scale_pos k
  have hsh := Datum.actual_scale_half k
  have he := (Scales.actual_frequency k).1
  have hpow : (1-scale k)^326402 ≤ 1 :=
    pow_le_one₀ (by linarith [Datum.actual_scale_lt_one k]) (by linarith)
  have hc : freqParam k ≤ 1/3106368 := by
    rw [(Scales.actual_frequency k).2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (1/3106368:ℝ))
  have hprod := mul_le_mul_of_nonneg_right Real.pi_lt_four.le he.le
  unfold period Datum.shift
  rw [show 2*(Real.pi*freqParam k/scale k)=(2*(Real.pi*freqParam k))/scale k by ring]
  exact (div_lt_one hs).2 (by linarith only [hsh,hprod,hc])

set_option maxHeartbeats 800000 in
/-- Equation (j10): the full localized second-derivative integral is at least the
exact mass on the period where the packet and the translated cutoff are on their plateaux. -/
theorem manuscript_weighted_mass (k : ℕ) :
    (scale k)^3 * (1024 * Real.pi) / freqParam k ≤
      ∫ x : ℝ, (deriv (deriv (localComponent cutoff datum (center k) 2)) x)^2 := by
  let f : ℝ → ℝ := localComponent cutoff datum (center k) (2 : Fin 3)
  change (scale k)^3 * (1024 * Real.pi) / freqParam k ≤
    ∫ x : ℝ, (deriv (deriv f) x)^2
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x ↦ cutoff (x - center k) * datum x 2)
    exact (Datum.cutoff_smooth.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_pi.mp Datum.smooth_datum 2)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport (fun x ↦ cutoff (x - center k) * datum x 2)
    exact (translated_cutoff_compact (center k)).mul_right
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2
  have hsupport : HasCompactSupport (fun x ↦ (deriv (deriv f) x)^2) :=
    hfc.deriv.deriv.comp_left (g := fun z : ℝ ↦ z^2) (by norm_num)
  have hI : Integrable (fun x ↦ (deriv (deriv f) x)^2) volume :=
    (hf''.continuous.pow 2).integrable_of_hasCompactSupport hsupport
  have hlt := actual_period_lt_one k
  have hperiod : (∫ x in center k..center k + period k, (deriv (deriv f) x)^2) =
      (scale k)^3 * (1024 * Real.pi) / freqParam k := by
    exact exact_period_mass (χ := cutoff) (rad := 1) (k := k)
      (fun z hz ↦ Datum.cutoff_plateau hz.le) hlt hlt
  have hab : center k ≤ center k + period k := le_add_of_nonneg_right (period_pos k).le
  rw [intervalIntegral.integral_of_le hab] at hperiod
  have hbound : (∫ x in Ioc (center k) (center k + period k), (deriv (deriv f) x)^2) ≤
      ∫ x : ℝ, (deriv (deriv f) x)^2 :=
    setIntegral_le_integral (s := Ioc (center k) (center k + period k)) hI
      (Eventually.of_forall fun x ↦ sq_nonneg _)
  rw [hperiod] at hbound
  exact hbound

end MajdaGradientBlowup.Proofs.SobolevDatum
