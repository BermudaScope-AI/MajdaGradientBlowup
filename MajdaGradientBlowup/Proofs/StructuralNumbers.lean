import MajdaGradientBlowup.Proofs.NonRich
import Mathlib.Analysis.Matrix.PosDef
import MajdaGradientBlowup.Cutoff

/-! The numeric eigenvalue bound for the paper's S=LᵀL, proved by its trace/determinant
argument, and the attained cutoff derivative. -/
noncomputable section
open MajdaGradientBlowup MajdaGradientBlowup.Geometry Set Filter
open scoped Topology BigOperators

namespace MajdaGradientBlowup.Proofs.StructuralNumbers

private theorem S_chart (Y : MajdaGradientBlowup.V) : symmetrizer (Geometry.chart Y) =
    (coeff Y).L.transpose * (coeff Y).L := by
  change (coeff (chartEquiv.symm (chartEquiv Y))).L.transpose *
    (coeff (chartEquiv.symm (chartEquiv Y))).L = _
  rw [Equiv.symm_apply_apply]

theorem detL (k : Coeff) : k.L.det = k.r/2 := by
  simp [Coeff.L, Matrix.det_fin_three, Coeff.r, Coeff.s]
  ring

theorem detS (Y : MajdaGradientBlowup.V) : (symmetrizer (Geometry.chart Y)).det = ((coeff Y).r/2)^2 := by
  rw [S_chart,Matrix.det_mul,Matrix.det_transpose,detL,pow_two]

theorem traceS (Y : MajdaGradientBlowup.V) : (symmetrizer (Geometry.chart Y)).trace =
    2+(coeff Y).a^2+(coeff Y).b^2+(coeff Y).h^2 := by
  rw [S_chart]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,
    Coeff.L,Fin.sum_univ_succ]
  ring

private theorem scalar_floor {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hdet : 1/4 < x*y*z) (htrace : x+y+z < 29) : 1/841 < x := by
  have bound : y+z < 29 := by linarith only [hx,htrace]
  have hm := mul_pos (sub_pos.mpr bound) (show 0 < 29+(y+z) by linarith only [hy,hz])
  have hprod : y*z ≤ 841/4 := by nlinarith only [hm,sq_nonneg (y-z)]
  nlinarith only [hdet,mul_le_mul_of_nonneg_left hprod hx.le]

/-- In fact every eigenvalue is greater than 1/841, for W=I exactly as in the paper. -/
theorem eigenvalue_floor (U : MajdaGradientBlowup.V) (i : Fin 3) :
    1/841 < ((symmetrizer_statement.2 U).1).1.eigenvalues i := by
  obtain ⟨Y,rfl⟩ := chart_bijective.surjective U
  let S := symmetrizer (Geometry.chart Y)
  have hp : S.PosDef := (symmetrizer_statement.2 _).1
  let q := hp.1.eigenvalues
  have detlt : (1:ℝ)/4 < S.det := by
    dsimp only [S]
    rw [detS]
    have hr := (chart_r_bounds Y).1
    nlinarith only [hr,sq_nonneg ((coeff Y).r-1)]
  have trlt : S.trace < 29 := by
    dsimp only [S]
    rw [traceS]
    have h1 := Real.abs_tanh_lt_one (Y 0)
    have h2 := Real.abs_tanh_lt_one (Y 0+Y 1)
    have h3 := Real.abs_tanh_lt_one (Y 0-Y 1)
    have small {a : ℝ} (ha : |a| < 1) : a^2 < 1 := by
      have h := abs_lt.mp ha
      nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+a by linarith [h.1])]
    change 2+Real.tanh (Y 0+Y 1)^2+Real.tanh (Y 0-Y 1)^2+(4+Real.tanh (Y 0))^2<29
    nlinarith only [small h1,small h2,small h3,(abs_lt.mp h1).2]
  rw [hp.1.det_eq_prod_eigenvalues] at detlt
  rw [hp.1.trace_eq_sum_eigenvalues] at trlt
  change (1:ℝ)/4 < ∏ i, q i at detlt
  change (∑ i, q i) < 29 at trlt
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_zero,
    Fin.sum_univ_zero,mul_one,add_zero] at detlt trlt
  change 1/841 < q i
  have h0 := hp.eigenvalues_pos (0:Fin 3)
  have h1 := hp.eigenvalues_pos (1:Fin 3)
  have h2 := hp.eigenvalues_pos (2:Fin 3)
  change (1:ℝ)/4 < q 0*(q 1*q 2) at detlt
  change q 0+(q 1+q 2) < 29 at trlt
  change 0 < q 0 at h0
  change 0 < q 1 at h1
  change 0 < q 2 at h2
  have f0 : 1/841 < q 0 := scalar_floor h0 h1 h2
    (by simpa only [mul_assoc] using detlt) (by simpa only [add_assoc] using trlt)
  have f1 : 1/841 < q 1 := scalar_floor h1 h0 h2
    (by simpa only [mul_comm,mul_left_comm,mul_assoc] using detlt)
    (by simpa only [add_comm,add_left_comm,add_assoc] using trlt)
  have f2 : 1/841 < q 2 := scalar_floor h2 h0 h1
    (by simpa only [mul_comm,mul_left_comm,mul_assoc] using detlt)
    (by simpa only [add_comm,add_left_comm,add_assoc] using trlt)
  fin_cases i
  · exact f0
  · exact f1
  · exact f2

private theorem half_slope : deriv Real.smoothTransition (1/2:ℝ) = 2 := by
  rw [Cutoff.transition_slope,show (1:ℝ)-1/2=1/2 by norm_num]
  have h : 0 < expNegInvGlue (1/2:ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  norm_num
  field_simp [h.ne',show expNegInvGlue (1/2:ℝ)+expNegInvGlue (1/2) ≠ 0 by positivity]
  ring

theorem cutoff_at_two : deriv cutoff 2 = -1 := by
  have hc : cutoff =ᶠ[𝓝 (2:ℝ)] fun y ↦ Real.smoothTransition ((3-y)/2) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<2 by norm_num)] with y hy
    rw [Datum.cutoff_transition,abs_of_pos hy]
  rw [hc.deriv_eq]
  have htr (v : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition v) v :=
    (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) v).hasDerivAt
  have inner : HasDerivAt (fun y : ℝ ↦ (3-y)/2) (-1/2) 2 :=
    ((hasDerivAt_id (2:ℝ)).const_sub 3).div_const 2
  have dh := (htr _).comp (h := fun y : ℝ ↦ (3-y)/2) 2 inner
  have hh := dh.deriv
  simp only [Function.comp_def] at hh
  rw [hh,show (3-(2:ℝ))/2=1/2 by norm_num,half_slope]
  norm_num

theorem cutoff_norm_exact : (⨆ x : ℝ, |deriv cutoff x|) = 1 := by
  have h : BddAbove (range fun x : ℝ ↦ |deriv cutoff x|) :=
    ⟨1,by rintro _ ⟨x,rfl⟩; exact Cutoff.cutoff_deriv_le_one x⟩
  apply le_antisymm (ciSup_le Cutoff.cutoff_deriv_le_one)
  simpa [cutoff_at_two] using (le_ciSup h (2:ℝ))

end MajdaGradientBlowup.Proofs.StructuralNumbers
