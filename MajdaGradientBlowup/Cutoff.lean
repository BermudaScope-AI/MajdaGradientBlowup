import MajdaGradientBlowup.Datum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Real Set Filter
open scoped Topology

namespace MajdaGradientBlowup.Cutoff

private theorem exp_pair_lower (w : ℝ) : 2+w^2 ≤ exp w + exp (-w) := by
  have hp (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ sinh y^2 := by
    simpa [sq] using mul_self_le_mul_self hy (self_le_sinh_iff.mpr hy)
  have hs : (w/2)^2 ≤ sinh (w/2)^2 := by
    rcases le_total 0 (w/2) with h|h
    · exact hp _ h
    · have H := hp (-(w/2)) (neg_nonneg.mpr h)
      rw [sinh_neg] at H
      nlinarith
  have hc := cosh_two_mul (w/2)
  rw [show 2*(w/2)=w by ring, cosh_sq, cosh_eq w] at hc
  linarith

private theorem glueD (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

theorem transition_slope (x : ℝ) :
    deriv smoothTransition x =
      ((x⁻¹)^2+((1-x)⁻¹)^2)*expNegInvGlue x*expNegInvGlue (1-x) /
        (expNegInvGlue x+expNegInvGlue (1-x))^2 := by
  have hd := (glueD (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hh := (glueD x).div ((glueD x).add hd) (Real.smoothTransition.pos_denom x).ne'
  simp only [Pi.add_apply, Function.comp_apply] at hh
  convert hh.deriv using 1 <;> first | rfl | (congr 1; ring)

theorem transition_deriv_le_two (x : ℝ) : |deriv smoothTransition x| ≤ 2 := by
  rw [transition_slope]
  by_cases hx : 0 < x
  · by_cases hy : 0 < 1-x
    · let a := x⁻¹
      let b := (1-x)⁻¹
      have ha : 0 < a := inv_pos.mpr hx
      have hb : 0 < b := inv_pos.mpr hy
      have hadd : a+b=a*b := by dsimp [a,b]; field_simp; ring
      have hab : 4 ≤ a*b := by
        by_contra! H
        have p := mul_pos (mul_pos ha hb) (sub_pos.mpr H)
        have eq := congrArg (fun v : ℝ ↦ v^2) hadd
        nlinarith [sq_nonneg (a-b)]
      have hu : a^2+b^2 ≤ 8+2*(a-b)^2 := by
        have eq := congrArg (fun v : ℝ ↦ v^2) hadd
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a*b-2 by linarith)]
      have hv : a^2+b^2 ≤ 2*(2+exp (a-b)+exp (-(a-b))) := by linarith [exp_pair_lower (a-b)]
      have e₁ : exp (a-b)*exp (-a) = exp (-b) := by rw [← exp_add]; congr 1; ring
      have e₂ : exp (-(a-b))*exp (-b) = exp (-a) := by rw [← exp_add]; congr 1; ring
      have e₃ : (2+exp (a-b)+exp (-(a-b)))*(exp (-a)*exp (-b)) =
          (exp (-a)+exp (-b))^2 := by
        linear_combination exp (-b)*e₁+exp (-a)*e₂
      have hmul := mul_le_mul_of_nonneg_right hv
        (mul_nonneg (exp_pos (-a)).le (exp_pos (-b)).le)
      simp only [expNegInvGlue, if_neg (not_le.mpr hx), if_neg (not_le.mpr hy)]
      change |(a^2+b^2)*exp (-a)*exp (-b)/(exp (-a)+exp (-b))^2| ≤ 2
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      calc _ ≤ (2*(2+exp (a-b)+exp (-(a-b))))*(exp (-a)*exp (-b)) := by
                simpa only [mul_assoc] using hmul
           _ = _ := by rw [mul_assoc, e₃]
    · rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt hy)]
      simp
  · rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt hx)]
    simp

theorem cutoff_deriv_le_one (x : ℝ) : |deriv cutoff x| ≤ 1 := by
  have htr (y : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition y) y :=
    (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) y).hasDerivAt
  rcases lt_trichotomy x 0 with h|rfl|h
  · have hc : cutoff =ᶠ[𝓝 x] fun y ↦ smoothTransition ((3+y)/2) := by
      filter_upwards [gt_mem_nhds h] with y hy
      rw [Datum.cutoff_transition,abs_of_neg hy,sub_neg_eq_add]
    have H := ((htr _).comp x (((hasDerivAt_id x).const_add 3).div_const 2)).deriv
    simp only [Function.comp_def, id_eq] at H
    rw [hc.deriv_eq, H]
    rw [abs_mul]; norm_num
    linarith [transition_deriv_le_two ((3+x)/2)]
  · have hc : cutoff =ᶠ[𝓝 0] fun _ ↦ (1:ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with y hy
      have hh : |y| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hy
      exact Datum.cutoff_plateau hh.le
    rw [hc.deriv_eq]; simp
  · have hc : cutoff =ᶠ[𝓝 x] fun y ↦ smoothTransition ((3-y)/2) := by
      filter_upwards [lt_mem_nhds h] with y hy
      rw [Datum.cutoff_transition,abs_of_pos hy]
    have H := ((htr _).comp x (((hasDerivAt_id x).const_sub 3).div_const 2)).deriv
    simp only [Function.comp_def, id_eq] at H
    rw [hc.deriv_eq, H]
    rw [abs_mul]; norm_num
    linarith [transition_deriv_le_two ((3-x)/2)]

end MajdaGradientBlowup.Cutoff
