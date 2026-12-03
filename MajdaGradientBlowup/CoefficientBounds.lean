import MajdaGradientBlowup.Compatibility
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MajdaGradientBlowup.Geometry MajdaGradientBlowup.Compatibility Real
open scoped BigOperators Topology

namespace MajdaGradientBlowup.Bounds

abbrev base : Mat := (coeff 0).Rhat
abbrev baseInv : Mat := (coeff 0).Lhat

private theorem coord (v : V) (i : Fin 3) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i

theorem tanh_abs_le (x : ℝ) : |tanh x| ≤ |x| := by
  have hd (q : ℝ) : HasDerivAt tanh (1/cosh q^2) q := by
    have h := (Real.hasDerivAt_sinh q).div (Real.hasDerivAt_cosh q) (Real.cosh_pos q).ne'
    have heq : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
    rw [← heq, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
    exact h
  have hl : LipschitzWith 1 tanh := lipschitzWith_of_nnnorm_deriv_le
    (fun q ↦ (hd q).differentiableAt) fun q ↦ by
      change ‖deriv tanh q‖ ≤ (1 : ℝ)
      rw [(hd q).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_one (by positivity)]
      nlinarith [one_le_cosh q, sq_nonneg (cosh q-1)]
  simpa [Real.dist_eq] using hl.dist_le_mul x 0

theorem base_psi (v : V) : |base.mulVec v 0| ≤ ‖v‖/2 := by
  have eq : base.mulVec v 0 = v 0/4-v 2/4 := by
    simp [base,Coeff.Rhat,coeff,Coeff.r,Coeff.s,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  rw [eq]
  calc _ ≤ |v 0/4|+|v 2/4| := by simpa [sub_eq_add_neg] using abs_add_le (v 0/4) (-(v 2/4))
       _ ≤ _ := by norm_num [abs_div]; linarith [coord v 0, coord v 2]

theorem base_y (v : V) : |base.mulVec v 1| ≤ 3*‖v‖/4 := by
  have eq : base.mulVec v 1 = -(v 0+v 1+v 2)/4 := by
    simp [base,Coeff.Rhat,coeff,Coeff.r,Coeff.s,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  rw [eq,abs_div,abs_neg]
  norm_num
  have h : |v 0+v 1+v 2| ≤ |v 0|+|v 1|+|v 2| :=
    (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  linarith [coord v 0, coord v 1, coord v 2]

theorem abs_s (v : V) : |(coeff (base.mulVec v)).s| ≤ 5*‖v‖/2 := by
  let Y := base.mulVec v
  have hd : |Y 0 - Y 1| ≤ |Y 0| + |Y 1| := by
    simpa [sub_eq_add_neg] using abs_add_le (Y 0) (-Y 1)
  calc _ ≤ |tanh (Y 0 + Y 1)| + |tanh (Y 0 - Y 1)| := abs_add_le .. 
       _ ≤ |Y 0 + Y 1| + |Y 0 - Y 1| := add_le_add (tanh_abs_le _) (tanh_abs_le _)
       _ ≤ _ := by linarith [base_psi v, base_y v, abs_add_le (Y 0) (Y 1), hd]

theorem abs_r_sub_four (v : V) : |(coeff (base.mulVec v)).r-4| ≤ 3*‖v‖ := by
  let Y := base.mulVec v
  have eq : (coeff Y).r - 4 = tanh (Y 0)+(coeff Y).s := by
    dsimp [coeff,Coeff.r,Coeff.s]; ring
  rw [eq]
  have hψ : |tanh (Y 0)| ≤ ‖v‖/2 := (tanh_abs_le _).trans (base_psi v)
  exact (abs_add_le ..).trans (by linarith [abs_s v])

theorem coefficient_abs (Y : V) (i : Fin 3) : |coefficient Y i| ≤ 1 := by
  let r := (coeff Y).r
  have hr : 1 ≤ r := (chart_r_bounds Y).1.le
  have hcos := one_le_cosh (gammaCLM i Y)
  have hc : 1 ≤ cosh (gammaCLM i Y)^2 := by nlinarith [sq_nonneg (cosh (gammaCLM i Y)-1)]
  have hr' : 1 ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  change |(1 / cosh (gammaCLM i Y)^2) / r^2| ≤ 1
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have h : 1 / cosh (gammaCLM i Y)^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hc
  linarith

theorem gamma_bound (v : V) (i : Fin 3) :
    |gammaCLM i (base.mulVec v)| ≤ 5*‖v‖/4 := by
  let Y := base.mulVec v
  have eq : gammaCLM i Y = Y 0-speeds i*Y 1 := rfl
  have hh : |MajdaGradientBlowup.speeds i| ≤ 1 := by fin_cases i <;> norm_num [MajdaGradientBlowup.speeds]
  rw [eq]
  calc _ ≤ |Y 0|+|speeds i*Y 1| := by simpa [sub_eq_add_neg] using abs_add_le (Y 0) (-(speeds i*Y 1))
       _ ≤ _ := by
         rw [abs_mul]
         have hm := mul_le_mul_of_nonneg_right hh (abs_nonneg (Y 1))
         linarith [base_psi v, base_y v]

private theorem second_sub (q : ℝ) : |second q-1| ≤ |q| := by
  have he : second q - 1 = -(tanh q)^2 := by
    rw [second,tanh_eq_sinh_div_cosh]; field_simp [ne_of_gt (cosh_pos q)]
    nlinarith [cosh_sq_sub_sinh_sq q]
  rw [he, abs_neg, abs_sq]
  have ha := (abs_tanh_lt_one q).le
  have h : |tanh q| * |tanh q| ≤ |tanh q| := mul_le_of_le_one_right (abs_nonneg _) ha
  nlinarith [tanh_abs_le q, sq_abs (tanh q)]

theorem coefficient_change (v : V) (i : Fin 3) :
    |coefficient (base.mulVec v) i-1/16| ≤ 7*‖v‖ := by
  let Y := base.mulVec v
  let r := (coeff Y).r
  let q := gammaCLM i Y
  have hr : 1 ≤ r := (chart_r_bounds Y).1.le
  have h7 : r ≤ 7 := (chart_r_bounds Y).2.le
  have hr2 : 1 ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  have eq : coefficient Y i - 1/16 = (second q-1)/r^2 + (4-r)*(4+r)/(16*r^2) := by
    change second q/r^2 -1/16 = _
    field_simp [show r≠0 by linarith]; ring
  rw [eq]
  calc _ ≤ |(second q-1)/r^2|+|(4-r)*(4+r)/(16*r^2)| := abs_add_le ..
       _ ≤ |q| + |4-r| * (4+r)/16 := by
         rw [abs_div,abs_div,abs_mul,abs_of_nonneg (show 0≤4+r by linarith),
           abs_of_nonneg (sq_nonneg r),abs_of_nonneg (show 0≤16*r^2 by positivity)]
         apply add_le_add
         · exact (div_le_self (abs_nonneg _) hr2).trans (second_sub q)
         · apply (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
           linarith
       _ ≤ _ := by
         have hprod := mul_le_mul_of_nonneg_left (show 4+r≤11 by linarith) (abs_nonneg (4-r))
         rw [abs_sub_comm 4 r] at hprod ⊢
         have hq : |q| ≤ 5*‖v‖/4 := gamma_bound v i
         have hu : |r-4| ≤ 3*‖v‖ := abs_r_sub_four v
         calc _ ≤ |q| + |r-4| * 11/16 := add_le_add le_rfl (div_le_div_of_nonneg_right hprod (by norm_num))
              _ ≤ _ := by linarith [norm_nonneg v]

theorem mulVec_bound (A : Mat) (M : ℝ) (hM : 0 ≤ M)
    (rows : ∀ i, ∑ j, |A i j| ≤ M) (p : V) : ‖A.mulVec p‖ ≤ M*‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).2
  intro i
  change |∑ j, A i j*p j| ≤ _
  calc _ ≤ ∑ j, |A i j*p j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ j, |A i j| * ‖p‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord p j) (abs_nonneg _)
       _ = (∑ j, |A i j|)*‖p‖ := (Finset.sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right (rows i) (norm_nonneg _)

theorem baseInv_bound (p : V) : ‖baseInv.mulVec p‖ ≤ 5*‖p‖ := by
  apply mulVec_bound _ _ (by norm_num) _ p
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_succ,baseInv,Coeff.Lhat,coeff,Coeff.r,Coeff.s]

theorem base_bound (p : V) : ‖base.mulVec p‖ ≤ 2*‖p‖ := by
  apply mulVec_bound _ _ (by norm_num) _ p
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_succ,base,Coeff.Rhat,coeff,Coeff.r,Coeff.s]

theorem speed_bound (p : V) : ‖Coeff.speeds.mulVec p‖ ≤ ‖p‖ := by
  simpa using mulVec_bound Coeff.speeds 1 zero_le_one
    (fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_succ, Coeff.speeds]) p

theorem base_cancel (p : V) : baseInv.mulVec (base.mulVec p) = p := by
  rw [Matrix.mulVec_mulVec, Coeff.left_right _ (ne_of_gt (lt_trans zero_lt_one (chart_r_bounds 0).1)),
    Matrix.one_mulVec]

private theorem diff_matrix (k : Coeff) (hr : k.r ≠ 0) :
    k.Rhat-base = !![1/k.r-1/4,0,-(1/k.r-1/4);
        -(1/k.r-1/4),-(1/k.r-1/4),-(1/k.r-1/4);
        k.s/k.r,k.s/k.r,k.s/k.r] := by
  have e : -k.h/k.r+1=k.s/k.r := by field_simp; simp [Coeff.r]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [base, Coeff.Rhat, coeff, Coeff.r, Coeff.s, Matrix.sub_apply] at * <;>
    first | assumption | (simp only [div_eq_mul_inv,one_mul] at *; linarith)

private theorem inv_r_diff (v : V) :
    |1/(coeff (base.mulVec v)).r-1/4| ≤ 3*‖v‖/4 := by
  let r := (coeff (base.mulVec v)).r
  have hr : 1 ≤ r := (chart_r_bounds _).1.le
  have h : 1/r-1/4 = (4-r)/(4*r) := by field_simp [show r≠0 by linarith]
  rw [h,abs_div,abs_of_nonneg (show 0≤4*r by linarith),abs_sub_comm]
  calc _ ≤ |r-4|/4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
       _ ≤ _ := div_le_div_of_nonneg_right (abs_r_sub_four v) (by norm_num)

theorem frame_diff_bound (v p : V) :
    ‖((coeff (base.mulVec v)).Rhat-base).mulVec p‖ ≤ (9*‖v‖)*‖p‖ := by
  apply mulVec_bound _ _ (by positivity) _ p
  intro i
  let k := coeff (base.mulVec v)
  have hr : 1 ≤ k.r := (chart_r_bounds _).1.le
  have hs : |k.s/k.r| ≤ 3*‖v‖ := by
    rw [abs_div,abs_of_nonneg (by linarith : 0≤k.r)]
    exact (div_le_self (abs_nonneg _) hr).trans (by linarith [abs_s v, norm_nonneg v])
  have hi : |1/k.r-1/4| ≤ 3*‖v‖ := by
    have hh : |1/k.r-1/4| ≤ 3*‖v‖/4 := inv_r_diff v
    linarith [norm_nonneg v]
  change ∑ j, |(k.Rhat-base) i j| ≤ _
  rw [diff_matrix k (by linarith)]
  simp only [one_div] at hi
  have hf : |(4 : ℝ)⁻¹ - k.r⁻¹| ≤ 3*‖v‖ := by rw [abs_sub_comm]; exact hi
  fin_cases i <;> simp [Fin.sum_univ_succ] <;> linarith [norm_nonneg v]

theorem state_velocity_bound (v p : V) :
    ‖Coeff.speeds.mulVec (baseInv.mulVec ((coeff (base.mulVec v)).Rhat.mulVec p)) -
      baseInv.mulVec ((coeff (base.mulVec v)).Rhat.mulVec (Coeff.speeds.mulVec p))‖
    ≤ 90*‖v‖*‖p‖ := by
  let k := coeff (base.mulVec v)
  have expand (w : V) : baseInv.mulVec (k.Rhat.mulVec w) =
      w + baseInv.mulVec ((k.Rhat-base).mulVec w) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, base_cancel]
    abel
  change ‖Coeff.speeds.mulVec (baseInv.mulVec (k.Rhat.mulVec p)) -
    baseInv.mulVec (k.Rhat.mulVec (Coeff.speeds.mulVec p))‖ ≤ _
  rw [expand, expand, Matrix.mulVec_add]
  have e (a b d : V) : a+b-(a+d)=b-d := by abel
  rw [e]
  apply (norm_sub_le ..).trans
  have ha := (speed_bound _).trans (baseInv_bound ((k.Rhat-base).mulVec p))
  have hb := baseInv_bound ((k.Rhat-base).mulVec (Coeff.speeds.mulVec p))
  have hx := frame_diff_bound v p
  have hy := frame_diff_bound v (Coeff.speeds.mulVec p)
  have hz := mul_le_mul_of_nonneg_left (speed_bound p) (by positivity : 0≤9*‖v‖)
  linarith [hy.trans hz]

private theorem coeff_items (Y : V) :
    |(coeff Y).h| ≤ 5 ∧ |(coeff Y).a| ≤ 1 ∧ |(coeff Y).b| ≤ 1 := by
  refine ⟨(abs_add_le ..).trans ?_, (abs_tanh_lt_one _).le, (abs_tanh_lt_one _).le⟩
  norm_num
  linarith [(abs_tanh_lt_one (Y 0)).le]

theorem left_bound (Y p : V) : ‖(coeff Y).L.mulVec p‖ ≤ 6*‖p‖ := by
  obtain ⟨hh,ha,hb⟩ := coeff_items Y
  apply mulVec_bound _ _ (by norm_num) _ _
  intro i
  fin_cases i <;> norm_num [Coeff.L, Fin.sum_univ_succ] <;> linarith

private theorem physical_matrix (k : Coeff) (hr : k.r ≠ 0) :
    k.J*k.Rhat=!![1-k.d/k.r,-k.d/k.r,-1-k.d/k.r;
      -1/k.r,-1/k.r,-1/k.r; -k.h/k.r,k.s/k.r,-k.h/k.r] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,Coeff.J,Coeff.Rhat,hr] <;> field_simp [hr] <;> ring

theorem right_bound (Y p : V) : ‖((coeff Y).J*(coeff Y).Rhat).mulVec p‖ ≤ 12*‖p‖ := by
  let k := coeff Y
  have hr : 1 ≤ k.r := (chart_r_bounds Y).1.le
  obtain ⟨hh,ha,hb⟩ := coeff_items Y
  have hd : |k.d/k.r| ≤ 2 := by
    rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ k.r)]
    apply (div_le_self (abs_nonneg _) hr).trans
    exact (by simpa [Coeff.d, sub_eq_add_neg] using
      (abs_add_le k.a (-k.b)).trans (show |k.a| + |-k.b| ≤ 2 by rw [abs_neg]; linarith))
  have hs : |k.s/k.r| ≤ 2 := by
    rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ k.r)]
    exact (div_le_self (abs_nonneg _) hr).trans ((abs_add_le ..).trans (by linarith))
  have hh' : |k.h/k.r| ≤ 5 := by
    rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ k.r)]
    exact (div_le_self (abs_nonneg _) hr).trans hh
  have hi : |1/k.r| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ 1/k.r by positivity), div_le_one (by linarith)]
    exact hr
  apply mulVec_bound _ _ (by norm_num) _ _
  intro i
  change ∑ j, |(k.J*k.Rhat) i j| ≤ _
  rw [physical_matrix k (by linarith)]
  have h1 : |1-k.d/k.r| ≤ 3 := by
    calc _ ≤ |(1:ℝ)| + |k.d/k.r| := by simpa [sub_eq_add_neg] using abs_add_le (1:ℝ) (-(k.d/k.r))
         _ ≤ _ := by norm_num; linarith
  have h2 : |-1-k.d/k.r| ≤ 3 := by
    calc _ ≤ |(-1:ℝ)| + |k.d/k.r| := by simpa [sub_eq_add_neg] using abs_add_le (-1:ℝ) (-(k.d/k.r))
         _ ≤ _ := by norm_num; linarith
  fin_cases i <;> norm_num [Fin.sum_univ_succ, neg_div] at * <;> linarith

end MajdaGradientBlowup.Bounds
