import MajdaGradientBlowup.Compatibility
import Mathlib.Analysis.Calculus.VectorField

/-! §4.  Compute the three transverse Lie brackets of the displayed physical eigenframe.
We differentiate the duality identity in chart coordinates and use the differential of Π to
return to physical state space.  Fin indices 0,1,2 correspond to the paper's 1,2,3. -/

noncomputable section
open Set MajdaGradientBlowup MajdaGradientBlowup.Geometry
open scoped ContDiff Topology BigOperators

namespace MajdaGradientBlowup.Proofs.Structure

abbrev V := MajdaGradientBlowup.V

def right (i : Fin 3) (u : V) := rightColumn (chartEquiv.symm u) i

def chartDirection (Y : V) (j : Fin 3) : V := ((coeff Y).Rhat).col j

def left (Y : V) (i : Fin 3) (v : V) : ℝ := (coeff Y).L.mulVec v i

theorem right_chart (Y : V) (i : Fin 3) : right i (Geometry.chart Y) = rightColumn Y i := by
  change rightColumn (chartEquiv.symm (chartEquiv Y)) i = _
  rw [Equiv.symm_apply_apply]

private theorem colSmooth (i : Fin 3) : ContDiff ℝ ω (fun Y : V ↦ rightColumn Y i) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ω (fun Y : V ↦ ∑ k : Fin 3, (coeff Y).J j k * (coeff Y).Rhat k i)
  exact ContDiff.sum fun k _ ↦ (matrix_entries_analytic j k).1.mul
    (matrix_entries_analytic k i).2.1

theorem rightSmooth (i : Fin 3) : ContDiff ℝ ω (right i) := (colSmooth i).comp inverse_analytic

theorem rightEig (u : V) (i : Fin 3) :
    fderiv ℝ MajdaGradientBlowup.flux u (right i u) = MajdaGradientBlowup.speeds i • right i u := by
  obtain ⟨Y, rfl⟩ := chart_bijective.surjective u
  rw [right_chart]
  exact column_eigen Y i

theorem frameIndependent (u : V) : LinearIndependent ℝ (fun i ↦ right i u) := by
  obtain ⟨Y, rfl⟩ := chart_bijective.surjective u
  simpa only [right_chart] using columns_independent Y

private def alpha (i : Fin 3) (Y : V) := Compatibility.prime i (Compatibility.gammaCLM i Y)

private theorem hprime (i : Fin 3) (x : ℝ) :
    HasDerivAt (Compatibility.prime i) (Compatibility.second x) x := by
  have ht : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have h := ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne')
  rw [← ht, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  exact h.const_add _

private theorem row_repr (Y v : V) (i : Fin 3) :
    left Y i v = Compatibility.wCLM i v - alpha i Y * v 1 := by
  fin_cases i <;>
    simp [left, Coeff.L, coeff, alpha, Compatibility.wCLM, Compatibility.gammaCLM,
      Compatibility.prime, MajdaGradientBlowup.speeds, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      ContinuousLinearMap.proj_apply] <;> ring

theorem left_right (Y : V) (i k : Fin 3) :
    left Y i (rightColumn Y k) = (1 : Geometry.Mat) i k := by
  have E := congrArg (fun M : Geometry.Mat ↦ M i k)
    (Coeff.left_right_physical (coeff Y) ((zero_lt_one.trans (chart_r_bounds Y).1).ne'))
  exact E

private theorem row_derivative (Y W : V) (i k : Fin 3) :
    left Y i ((fderiv ℝ (fun Z ↦ rightColumn Z k) Y) W) =
      (Compatibility.second (Compatibility.gammaCLM i Y) * (Compatibility.gammaCLM i W)) *
        rightColumn Y k 1 := by
  let C := fun Z : V ↦ rightColumn Z k
  let pr : V →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let ray := fun t : ℝ ↦ Y + t • W
  have hr : HasDerivAt ray W 0 := by
    simpa [ray] using (((hasDerivAt_id (0:ℝ)).smul_const W).const_add Y)
  have h0 : ray 0 = Y := by simp [ray]
  have hC : HasDerivAt (fun t ↦ C (ray t)) ((fderiv ℝ C Y) W) 0 := by
    have hd := (colSmooth k).differentiable (by simp) Y
    have hh := (show DifferentiableAt ℝ C (ray 0) by simpa [h0] using hd).hasFDerivAt
    simpa only [Function.comp_def, h0] using hh.comp_hasDerivAt 0 hr
  have hA : HasDerivAt (fun t ↦ alpha i (ray t))
      (Compatibility.second (Compatibility.gammaCLM i Y) * Compatibility.gammaCLM i W) 0 := by
    have hc := (Compatibility.gammaCLM i).hasFDerivAt.comp_hasDerivAt 0 hr
    have he := (hprime i (Compatibility.gammaCLM i (ray 0))).comp 0 hc
    simpa [Function.comp_def, alpha, h0] using he
  have hl := (Compatibility.wCLM i).hasFDerivAt.comp_hasDerivAt 0 hC
  have hp := pr.hasFDerivAt.comp_hasDerivAt 0 hC
  have he := hl.sub (hA.mul hp)
  have hfun : (fun t : ℝ ↦ (Compatibility.wCLM i) (C (ray t)) -
      alpha i (ray t) * pr (C (ray t))) = (fun _ ↦ (1 : Geometry.Mat) i k) := by
    funext t
    exact (row_repr (ray t) (C (ray t)) i).symm.trans (left_right (ray t) i k)
  have hcst := congrArg (fun g : ℝ → ℝ ↦ deriv g 0) hfun
  simp only [deriv_const] at hcst
  change deriv (fun t ↦ (Compatibility.wCLM i) (C (ray t)) - alpha i (ray t) * pr (C (ray t))) 0 = 0 at hcst
  change HasDerivAt (fun t ↦ (Compatibility.wCLM i) (C (ray t)) -
    alpha i (ray t) * pr (C (ray t))) _ 0 at he
  rw [he.deriv] at hcst
  simp only [Function.comp_apply, h0] at hcst
  rw [row_repr]
  change _ - alpha i Y * pr ((fderiv ℝ C Y) W) = _
  change _ - (_ * pr (C Y) + alpha i Y * pr ((fderiv ℝ C Y) W)) = 0 at hcst
  change Compatibility.wCLM i (fderiv ℝ C Y W) - alpha i Y * pr (fderiv ℝ C Y W) =
    (Compatibility.second (Compatibility.gammaCLM i Y) * Compatibility.gammaCLM i W) * pr (C Y)
  linarith only [hcst]

private theorem deriv_right (Y : V) (j k : Fin 3) :
    fderiv ℝ (right k) (Geometry.chart Y) (right j (Geometry.chart Y)) =
    fderiv ℝ (fun Z ↦ rightColumn Z k) Y (chartDirection Y j) := by
  have hf : right k ∘ Geometry.chart = (fun Z ↦ rightColumn Z k) := funext fun Z ↦ right_chart Z k
  have hd := congrArg (fun f : V → V ↦ fderiv ℝ f Y (chartDirection Y j)) hf
  rw [fderiv_comp Y ((rightSmooth k).differentiable (by simp) _)
    (chart_analytic.differentiable (by simp) _), ContinuousLinearMap.comp_apply, fderiv_chart] at hd
  have he : (coeff Y).J.mulVec (chartDirection Y j) = rightColumn Y j := by
    exact Matrix.mulVec_single_one ((coeff Y).J * (coeff Y).Rhat) j |>.symm.trans <| by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rw [right_chart]
  rwa [he] at hd

private theorem hat_y (Y : V) (j : Fin 3) :
    chartDirection Y j 1 = -1 / (coeff Y).r := by
  fin_cases j <;> rfl

private theorem phys_y (Y : V) (j : Fin 3) : rightColumn Y j 1 = -1 / (coeff Y).r := by
  fin_cases j <;> simp [rightColumn, Matrix.col, Coeff.J, Coeff.Rhat]

private theorem gamma_hat (Y : V) (i j : Fin 3) : Compatibility.gammaCLM i (chartDirection Y j) =
    (MajdaGradientBlowup.speeds i - MajdaGradientBlowup.speeds j) / (coeff Y).r := by
  have hr := (zero_lt_one.trans (chart_r_bounds Y).1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [Compatibility.gammaCLM, MajdaGradientBlowup.speeds, chartDirection, Coeff.Rhat, Matrix.col,
      ContinuousLinearMap.proj_apply] <;> field_simp [hr] <;> ring

/-- The bracket is mathlib's actual Lie bracket, not a freely specified coefficient. -/
theorem bracket_formula (Y : V) (i j k : Fin 3) :
    left Y i (VectorField.lieBracket ℝ (right j) (right k) (Geometry.chart Y)) =
      Compatibility.second (Compatibility.gammaCLM i Y) *
        (MajdaGradientBlowup.speeds j - MajdaGradientBlowup.speeds k) / (coeff Y).r^2 := by
  change left Y i (fderiv ℝ (right k) _ _ - fderiv ℝ (right j) _ _) = _
  rw [deriv_right, deriv_right]
  change ((coeff Y).L.mulVec (_ - _) : V) i = _
  rw [Matrix.mulVec_sub]
  change left Y i _ - left Y i _ = _
  rw [row_derivative, row_derivative, gamma_hat, gamma_hat, phys_y, phys_y]
  ring

/-- All three annihilator planes fail the Lie bracket test everywhere. The other two actual
eigenvector fields are sections of each plane by 'left_right'. -/
def AllThreeNonInvolutive : Prop :=
  ∀ u : V, ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    left (chartEquiv.symm u) i (VectorField.lieBracket ℝ (right j) (right k) u) ≠ 0

theorem allThreeNonInvolutive : AllThreeNonInvolutive := by
  intro u i
  obtain ⟨Y,rfl⟩ := chart_bijective.surjective u
  change ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    left (chartEquiv.symm (chartEquiv Y)) i (VectorField.lieBracket ℝ (right j) (right k) _) ≠ 0
  rw [Equiv.symm_apply_apply]
  have hn (j : Fin 3) : Compatibility.second (Compatibility.gammaCLM j Y) ≠ 0 :=
    div_ne_zero one_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne')
  have hr := pow_ne_zero 2 (zero_lt_one.trans (chart_r_bounds Y).1).ne'
  fin_cases i
  · refine ⟨1,2,by decide,by decide,by decide,?_⟩
    rw [bracket_formula]
    exact div_ne_zero (mul_ne_zero (hn _) (by change (0 : ℝ) - 1 ≠ 0; norm_num)) hr
  · refine ⟨0,2,by decide,by decide,by decide,?_⟩
    rw [bracket_formula]
    exact div_ne_zero (mul_ne_zero (hn _) (by change (-1 : ℝ) - 1 ≠ 0; norm_num)) hr
  · refine ⟨0,1,by decide,by decide,by decide,?_⟩
    rw [bracket_formula]
    exact div_ne_zero (mul_ne_zero (hn _) (by change (-1 : ℝ) - 0 ≠ 0; norm_num)) hr

end MajdaGradientBlowup.Proofs.Structure
