import MajdaGradientBlowup.Compatibility
import MajdaGradientBlowup.Datum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Theorem on unbounded second spatial derivatives. The hypotheses supplied by tracking
and single-packet assembly are explicit in the final geometric comparison. -/

noncomputable section
open Set Filter MajdaGradientBlowup
open scoped Topology ContDiff BigOperators

namespace MajdaGradientBlowup.Proofs.Higher

def chartState (U : V) : V := Geometry.chartEquiv.symm U

def hcoef (U : V) : ℝ := 4 + Real.tanh (chartState U 0)

/-- The second physical characteristic derivative. Here the two component indices are
one below the paper's printed indices. -/
def q₂ (f : ℝ → V) (x : ℝ) : ℝ := -hcoef (f x) * (deriv f x) 1 + (deriv f x) 2

theorem q₂_eq_projection (f : ℝ → V) (x : ℝ) :
    q₂ f x = (Geometry.coeff (chartState (f x))).L.mulVec (deriv f x) 1 := by
  simp [q₂, hcoef, Geometry.Coeff.L, Geometry.coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem tanh_derivative (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have ht : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have h := ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne')
  rw [← ht, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  exact h

theorem abs_hcoef (U : V) : |hcoef U| ≤ 5 := by
  exact (abs_add_le _ _).trans (by linarith [Real.abs_tanh_lt_one (chartState U 0),
    (by norm_num : |(4:ℝ)| = 4)])

private theorem chart_inverse_direction (U W : V) :
    (fderiv ℝ chartState U W) 0 =
      (W 0 - (Geometry.coeff (chartState U)).d * W 1) / (Geometry.coeff (chartState U)).r := by
  have hinv : Differentiable ℝ chartState := Geometry.inverse_analytic.differentiable (by simp)
  have hid : Geometry.chart ∘ chartState = id := funext fun x ↦ Geometry.chartEquiv.apply_symm_apply x
  have he := congrArg (fun g : V → V ↦ fderiv ℝ g U W) hid
  rw [fderiv_comp U (Geometry.chart_analytic.differentiable (by simp) _) (hinv U),
    ContinuousLinearMap.comp_apply, Geometry.fderiv_chart, fderiv_id, ContinuousLinearMap.id_apply] at he
  have e₀ := congrFun he (0 : Fin 3)
  have e₁ := congrFun he (1 : Fin 3)
  simp only [Geometry.Coeff.J, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e₀ e₁
  simp at e₀ e₁
  have hr := zero_lt_one.trans (Geometry.chart_r_bounds (chartState U)).1
  apply (eq_div_iff hr.ne').mpr
  rw [← e₁]
  linarith only [e₀]

private theorem chart_inverse_first_bound (U W : V) :
    |(fderiv ℝ chartState U W) 0| ≤ 3 * ‖W‖ := by
  let Y := chartState U
  have h₀ : |W 0| ≤ ‖W‖ := norm_le_pi_norm W 0
  have h₁ : |W 1| ≤ ‖W‖ := norm_le_pi_norm W 1
  have hd : |(Geometry.coeff Y).d| ≤ 2 := by
    apply (abs_sub _ _).trans
    change |Real.tanh (Y 0+Y 1)| + |Real.tanh (Y 0-Y 1)| ≤ 2
    linarith [Real.abs_tanh_lt_one (Y 0+Y 1),Real.abs_tanh_lt_one (Y 0-Y 1)]
  have hr := (Geometry.chart_r_bounds Y).1
  rw [chart_inverse_direction, abs_div, abs_of_pos (zero_lt_one.trans hr), div_le_iff₀ (zero_lt_one.trans hr)]
  have ha := abs_sub (W 0) ((Geometry.coeff Y).d * W 1)
  rw [abs_mul] at ha
  have hP := mul_le_mul hd h₁ (abs_nonneg (W 1)) (by norm_num : (0:ℝ)≤2)
  change |W 0 - (Geometry.coeff Y).d * W 1| ≤ 3*‖W‖ * (Geometry.coeff Y).r
  nlinarith only [h₀, ha,hP, mul_nonneg (sub_nonneg.mpr hr.le) (norm_nonneg W)]

private theorem hcoef_deriv_bound {f : ℝ → V} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    ∃ d : ℝ, HasDerivAt (fun y ↦ hcoef (f y)) d x ∧ |d| ≤ 3*‖deriv f x‖ := by
  have hinv : Differentiable ℝ chartState := Geometry.inverse_analytic.differentiable (by simp)
  have hi := (hinv (f x)).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  have hj := hasDerivAt_pi.1 hi (0 : Fin 3)
  have hh := ((tanh_derivative ((chartState (f x)) 0)).comp x hj).const_add 4
  refine ⟨_,hh,?_⟩
  have hcosh := Real.one_le_cosh ((chartState (f x)) 0)
  have hcoefle : |1 / Real.cosh ((chartState (f x)) 0)^2| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_one (by positivity)]
    nlinarith only [hcosh,sq_nonneg (Real.cosh (chartState (f x) 0)-1)]
  rw [abs_mul]
  exact (mul_le_mul hcoefle (chart_inverse_first_bound (f x) (deriv f x)) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

/-- The bound obtained by differentiating the actual second-coframe-row identity. -/
theorem q₂_deriv_bound {f : ℝ → V} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    DifferentiableAt ℝ (q₂ f) x ∧
      |deriv (q₂ f) x| ≤ 6*‖deriv (deriv f) x‖ + 3*‖deriv f x‖^2 := by
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd2 := ((hdf.differentiable one_ne_zero x).hasDerivAt)
  have hu₂ := hasDerivAt_pi.1 hd2 (1:Fin 3)
  have hu₃ := hasDerivAt_pi.1 hd2 (2:Fin 3)
  obtain ⟨d,hd,hdb⟩ := hcoef_deriv_bound (hf.differentiable (by norm_num) x)
  have hq := (hd.neg.mul hu₂).add hu₃
  refine ⟨hq.differentiableAt,?_⟩
  rw [show deriv (q₂ f) x = _ from hq.deriv]
  have hp : |deriv f x 1| ≤ ‖deriv f x‖ := norm_le_pi_norm (deriv f x) (1:Fin 3)
  have hp₂ : |deriv (deriv f) x 1| ≤ ‖deriv (deriv f) x‖ := norm_le_pi_norm (deriv (deriv f) x) (1:Fin 3)
  have hp₃ : |deriv (deriv f) x 2| ≤ ‖deriv (deriv f) x‖ := norm_le_pi_norm (deriv (deriv f) x) (2:Fin 3)
  have h1 := mul_le_mul hdb hp (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have h2 := mul_le_mul (abs_hcoef (f x)) hp₂ (abs_nonneg _) (by norm_num : (0:ℝ)≤5)
  calc
    _ ≤ |(-d) * deriv f x 1| + |-hcoef (f x) * deriv (deriv f) x 1| +
        |deriv (deriv f) x 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by simp only [abs_mul,abs_neg]; nlinarith only [h1,h2,hp₃]

def delta (k : ℕ) := Datum.shift k / 2

theorem delta_pos (k : ℕ) : 0 < delta k := div_pos (Datum.shift_pos k) (by norm_num)

theorem delta_limit : Tendsto delta atTop (𝓝 0) := by
  change Tendsto (fun k ↦ Datum.shift k / 2) atTop (𝓝 0)
  simpa using Datum.shift_limit.div_const 2

/-- For a fixed physical time, a jump of 31 across the paper's physical distances
π εₙ/(2 sₙ) makes the actual characteristic gradient derivative unbounded by the MVT.
Consequently an everywhere-finite global bound on the physical second derivative is impossible. -/
theorem second_unbounded_of_two_point_jump {f : ℝ → V}
    (hf : ContDiff ℝ 2 f) {M : ℝ} (hu : ∀ x, ‖deriv f x‖ ≤ M)
    (jump : ∀ᶠ k : ℕ in atTop,
      31 ≤ |q₂ f (center k + delta k) - q₂ f (center k)|) :
    ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv f) x‖) := by
  rintro ⟨B,hB⟩
  have hBn (x : ℝ) := hB (mem_range_self x)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hBn 0)
  let K := 6*B+3*M^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨k, hsmall, hlarge⟩ :=
    ((delta_limit.eventually (gt_mem_nhds (show 0 < 31/(K+1) by positivity))).and jump).exists
  have hd := delta_pos k
  have hl : center k < center k+delta k := lt_add_of_pos_right _ hd
  have hq (x : ℝ) := q₂_deriv_bound hf x
  have hqd : Differentiable ℝ (q₂ f) := fun x ↦ (hq x).1
  obtain ⟨z, _, hz⟩ := exists_deriv_eq_slope (q₂ f) hl hqd.continuous.continuousOn hqd.differentiableOn
  rw [add_sub_cancel_left] at hz
  have hbig : 31 ≤ |deriv (q₂ f) z| * delta k := by
    rw [hz, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
    exact hlarge
  have wz : |deriv (q₂ f) z| ≤ K := by
    have hs := mul_self_le_mul_self (norm_nonneg (deriv f z)) (hu z)
    dsimp [K]
    nlinarith only [(hq z).2,hBn z,hs]
  have hit := mul_le_mul_of_nonneg_right wz hd.le
  have hlt := (lt_div_iff₀ (show 0 < K+1 by positivity)).1 hsmall
  nlinarith only [hbig,hit,hlt,hd]

end MajdaGradientBlowup.Proofs.Higher
