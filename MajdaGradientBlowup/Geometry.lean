import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MajdaGradientBlowup.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The explicit chart, differentiated flux and characteristic algebra in Sections 1–2. -/

noncomputable section

open scoped ContDiff Topology

namespace MajdaGradientBlowup.Geometry

abbrev State := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def P (x : ℝ) := Real.log (Real.cosh x)
def H (x : ℝ) := 4 * x + P x

theorem hasDerivAt_P (x : ℝ) : HasDerivAt P (Real.tanh x) x := by
  change HasDerivAt (Real.log ∘ Real.cosh) _ _
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
  exact (Real.hasDerivAt_log (Real.cosh_pos x).ne').comp x (Real.hasDerivAt_cosh x)

theorem hasDerivAt_H (x : ℝ) : HasDerivAt H (4 + Real.tanh x) x := by
  change HasDerivAt ((fun y : ℝ ↦ 4 * y) + P) _ _
  simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add (hasDerivAt_P x)

structure Coeff where
  h : ℝ
  a : ℝ
  b : ℝ

def coeff (Y : State) : Coeff :=
  ⟨4 + Real.tanh (Y 0), Real.tanh (Y 0 + Y 1), Real.tanh (Y 0 - Y 1)⟩

namespace Coeff

def s (k : Coeff) := k.a + k.b
def d (k : Coeff) := k.a - k.b
def r (k : Coeff) := k.h + k.s

def J (k : Coeff) : Mat := !![k.r, k.d, 0; 0, 1, 0; 0, 0, 1]
def B (k : Coeff) : Mat := !![0, k.s/k.r, 1/k.r; 1, 0, 0; k.h, 0, 0]
def fluxJ (k : Coeff) : Mat := !![k.d, k.s, 1; 1, 0, 0; k.h, 0, 0]
def L (k : Coeff) : Mat := !![1/2, -k.a, -1/2; 0, -k.h, 1; -1/2, -k.b, -1/2]
def Lhat (k : Coeff) : Mat := !![k.r/2, -k.s/2, -1/2; 0, -k.h, 1; -k.r/2, -k.s/2, -1/2]
def Rhat (k : Coeff) : Mat :=
  !![1/k.r, 0, -1/k.r; -1/k.r, -1/k.r, -1/k.r; -k.h/k.r, k.s/k.r, -k.h/k.r]
def speeds : Mat := !![-1, 0, 0; 0, 0, 0; 0, 0, 1]

theorem chart_fluxJ (k : Coeff) (hr : k.r ≠ 0) : k.J * k.B = k.fluxJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, J, B, fluxJ, hr]
  field_simp [hr]

theorem left_chart (k : Coeff) : k.L * k.J = k.Lhat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J, L, Lhat, d, s] <;> ring

theorem left_right (k : Coeff) (hr : k.r ≠ 0) : k.Lhat * k.Rhat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Lhat, Rhat, hr] <;>
    field_simp [hr] <;> unfold r <;> ring

theorem right_eigen (k : Coeff) (hr : k.r ≠ 0) : k.B * k.Rhat = k.Rhat * speeds := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, B, Rhat, speeds] <;>
    field_simp [hr] <;> unfold r <;> ring

theorem left_right_physical (k : Coeff) (hr : k.r ≠ 0) : k.L * (k.J * k.Rhat) = 1 := by
  rw [← Matrix.mul_assoc, left_chart, left_right _ hr]

theorem flux_right_eigen (k : Coeff) (hr : k.r ≠ 0) :
    k.fluxJ * k.Rhat = (k.J * k.Rhat) * speeds := by
  rw [← chart_fluxJ _ hr, Matrix.mul_assoc, right_eigen _ hr, ← Matrix.mul_assoc]

end Coeff

theorem chart_r_bounds (Y : State) : 1 < (coeff Y).r ∧ (coeff Y).r < 7 := by
  dsimp [coeff, Coeff.r, Coeff.s]
  constructor
  · linarith [Real.neg_one_lt_tanh (Y 0), Real.neg_one_lt_tanh (Y 0 + Y 1),
      Real.neg_one_lt_tanh (Y 0 - Y 1)]
  · linarith [Real.tanh_lt_one (Y 0), Real.tanh_lt_one (Y 0 + Y 1),
      Real.tanh_lt_one (Y 0 - Y 1)]

def chart (Y : State) : State :=
  ![H (Y 0) + P (Y 0 + Y 1) + P (Y 0 - Y 1), Y 1, Y 2]

/-- The physical flux composed with the chart, specified without using an inverse chart. -/
def chartFlux (Y : State) : State :=
  ![Y 2 + P (Y 0 + Y 1) - P (Y 0 - Y 1), Y 0, H (Y 0)]

private abbrev pr (i : Fin 3) : State →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def chartRows (k : Coeff) : Fin 3 → State →L[ℝ] ℝ :=
  ![k.h • pr 0 + k.a • (pr 0 + pr 1) + k.b • (pr 0 - pr 1), pr 1, pr 2]

private def fluxRows (k : Coeff) : Fin 3 → State →L[ℝ] ℝ :=
  ![pr 2 + k.a • (pr 0 + pr 1) - k.b • (pr 0 - pr 1), pr 0, k.h • pr 0]

private theorem component_derivs (Y : State) :
    HasFDerivAt (fun Z : State ↦ H (Z 0)) ((coeff Y).h • pr 0) Y ∧
    HasFDerivAt (fun Z : State ↦ P (Z 0 + Z 1)) ((coeff Y).a • (pr 0 + pr 1)) Y ∧
    HasFDerivAt (fun Z : State ↦ P (Z 0 - Z 1)) ((coeff Y).b • (pr 0 - pr 1)) Y := by
  have h₀ := hasFDerivAt_apply (𝕜 := ℝ) 0 Y
  have h₁ := hasFDerivAt_apply (𝕜 := ℝ) 1 Y
  have HH := (hasDerivAt_H (Y 0)).comp_hasFDerivAt (f := fun Z : State ↦ Z 0) Y h₀
  have PP := (hasDerivAt_P (Y 0 + Y 1)).comp_hasFDerivAt (f := fun Z : State ↦ Z 0 + Z 1)
    Y (h₀.add h₁)
  have QQ := (hasDerivAt_P (Y 0 - Y 1)).comp_hasFDerivAt (f := fun Z : State ↦ Z 0 - Z 1)
    Y (h₀.sub h₁)
  exact ⟨HH, PP, QQ⟩

private theorem chart_deriv (Y : State) :
    HasFDerivAt chart (ContinuousLinearMap.pi (chartRows (coeff Y))) Y := by
  obtain ⟨hH, ha, hb⟩ := component_derivs Y
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hH.add ha).add hb
  · exact hasFDerivAt_apply (𝕜 := ℝ) 1 Y
  · exact hasFDerivAt_apply (𝕜 := ℝ) 2 Y

private theorem flux_deriv (Y : State) :
    HasFDerivAt chartFlux (ContinuousLinearMap.pi (fluxRows (coeff Y))) Y := by
  obtain ⟨hH, ha, hb⟩ := component_derivs Y
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((hasFDerivAt_apply (𝕜 := ℝ) 2 Y).add ha).sub hb
  · exact hasFDerivAt_apply (𝕜 := ℝ) 0 Y
  · exact hH

/-- The Fréchet derivative of the concrete chart, applied to an arbitrary direction. -/
theorem fderiv_chart (Y W : State) : fderiv ℝ chart Y W = (coeff Y).J.mulVec W := by
  rw [(chart_deriv Y).fderiv]
  ext i
  fin_cases i <;> simp [chartRows, pr, Coeff.J, Coeff.r, Coeff.s, Coeff.d, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, ContinuousLinearMap.pi_apply]
  ring

/-- The Fréchet derivative of the concrete flux in chart coordinates. -/
theorem fderiv_chartFlux (Y W : State) :
    fderiv ℝ chartFlux Y W = (coeff Y).fluxJ.mulVec W := by
  rw [(flux_deriv Y).fderiv]
  ext i
  fin_cases i <;> simp [fluxRows, pr, Coeff.fluxJ, Coeff.s, Coeff.d, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, ContinuousLinearMap.pi_apply]
  ring

def slice (y ψ : ℝ) := H ψ + P (ψ + y) + P (ψ - y)

private theorem slice_deriv (y ψ : ℝ) :
    HasDerivAt (slice y) ((coeff ![ψ, y, 0]).r) ψ := by
  have plus := (hasDerivAt_id ψ).add_const y
  have minus := (hasDerivAt_id ψ).sub_const y
  change HasDerivAt ((H + (P ∘ fun x : ℝ ↦ x + y)) + (P ∘ fun x : ℝ ↦ x - y)) _ _
  simpa [coeff, Coeff.r, Coeff.s, Function.comp_def, add_assoc] using
    (((hasDerivAt_H ψ).add ((hasDerivAt_P (ψ + y)).comp ψ plus)).add
      ((hasDerivAt_P (ψ - y)).comp ψ minus))

theorem slice_bijective (y : ℝ) : Function.Bijective (slice y) := by
  have hd : Differentiable ℝ (slice y) := fun t ↦ (slice_deriv y t).differentiableAt
  have hb (t : ℝ) : 1 < deriv (slice y) t := by
    rw [(slice_deriv y t).deriv]
    exact (chart_r_bounds ![t, y, 0]).1
  refine ⟨(strictMono_of_deriv_pos fun t ↦ lt_trans zero_lt_one (hb t)).injective, ?_⟩
  intro q
  let m := |q - slice y 0|
  have hm : 0 ≤ m := abs_nonneg _
  have hs {a b : ℝ} (h : a ≤ b) : b - a ≤ slice y b - slice y a := by
    simpa using mul_sub_le_image_sub_of_le_deriv hd (fun t ↦ (hb t).le) h
  have hleft : slice y (-m) ≤ q := by
    have := hs (show -m ≤ 0 by linarith)
    linarith [neg_abs_le (q - slice y 0)]
  have hright : q ≤ slice y m := by
    have := hs (show 0 ≤ m from hm)
    linarith [le_abs_self (q - slice y 0)]
  obtain ⟨x, _, eq⟩ := intermediate_value_Icc (show -m ≤ m by linarith)
    hd.continuous.continuousOn (show q ∈ Set.Icc (slice y (-m)) (slice y m) from ⟨hleft, hright⟩)
  exact ⟨x, eq⟩

theorem chart_bijective : Function.Bijective chart := by
  constructor
  · intro U V huv
    have h₁ : U 1 = V 1 := congrFun huv 1
    have h₂ : U 2 = V 2 := congrFun huv 2
    have h₀ : slice (U 1) (U 0) = slice (V 1) (V 0) := congrFun huv 0
    rw [← h₁] at h₀
    have hψ := (slice_bijective (U 1)).injective h₀
    ext i
    fin_cases i <;> assumption
  · intro U
    obtain ⟨ψ, hψ⟩ := (slice_bijective (U 1)).surjective (U 0)
    refine ⟨![ψ, U 1, U 2], ?_⟩
    ext i
    fin_cases i
    · exact hψ
    · rfl
    · rfl

def chartEquiv : State ≃ State := Equiv.ofBijective chart chart_bijective

def physicalFlux (U : State) := chartFlux (chartEquiv.symm U)

theorem physicalFlux_chart (Y : State) : physicalFlux (chart Y) = chartFlux Y := by
  change chartFlux (chartEquiv.symm (chartEquiv Y)) = chartFlux Y
  rw [chartEquiv.symm_apply_apply]

private theorem contDiff_P : ContDiff ℝ ω P :=
  Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'

private theorem contDiff_H : ContDiff ℝ ω H := (contDiff_const.mul contDiff_id).add contDiff_P

theorem chart_analytic : ContDiff ℝ ω chart := by
  apply contDiff_pi.mpr
  intro i
  have f (j : Fin 3) : ContDiff ℝ ω fun Y : State ↦ Y j := (pr j).contDiff
  fin_cases i
  · exact ((contDiff_H.comp (f 0)).add (contDiff_P.comp ((f 0).add (f 1)))).add
      (contDiff_P.comp ((f 0).sub (f 1)))
  · exact f 1
  · exact f 2

private theorem chartFlux_analytic : ContDiff ℝ ω chartFlux := by
  apply contDiff_pi.mpr
  intro i
  have f (j : Fin 3) : ContDiff ℝ ω fun Y : State ↦ Y j := (pr j).contDiff
  fin_cases i
  · exact ((f 2).add (contDiff_P.comp ((f 0).add (f 1)))).sub
      (contDiff_P.comp ((f 0).sub (f 1)))
  · exact f 0
  · exact contDiff_H.comp (f 0)

private theorem chart_linear_injective (Y : State) : Function.Injective (fderiv ℝ chart Y) := by
  intro U V huv
  rw [fderiv_chart, fderiv_chart] at huv
  have eqn (i : Fin 3) := congrFun huv i
  have he₀ := eqn 0
  have he₁ := eqn 1
  have he₂ := eqn 2
  simp [Coeff.J, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at he₀ he₁ he₂
  rw [he₁] at he₀
  have hr : (coeff Y).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds Y).1)
  have heψ : U 0 = V 0 := mul_left_cancel₀ hr (add_right_cancel he₀)
  ext i
  fin_cases i <;> assumption

private def chartLinearEquiv (Y : State) : State ≃L[ℝ] State :=
  (LinearEquiv.ofBijective (fderiv ℝ chart Y).toLinearMap
    ⟨chart_linear_injective Y, LinearMap.surjective_of_injective
      (f := (fderiv ℝ chart Y).toLinearMap) (chart_linear_injective Y)⟩
  ).toContinuousLinearEquiv

/-- The global inverse agrees locally with the analytic inverse supplied by the IFT. -/
theorem inverse_analytic : ContDiff ℝ ω (chartEquiv.symm : State → State) := by
  rw [contDiff_iff_contDiffAt]
  intro U
  obtain ⟨Y, rfl⟩ := chart_bijective.surjective U
  have he : (chartLinearEquiv Y : State →L[ℝ] State) = fderiv ℝ chart Y := by
    ext W i
    rfl
  have hd : HasFDerivAt chart (chartLinearEquiv Y : State →L[ℝ] State) Y := by
    rw [he]
    exact (chart_deriv Y).differentiableAt.hasFDerivAt
  have ha : ContDiffAt ℝ ω chart Y := chart_analytic.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  apply (ha.to_localInverse hd hn).congr_of_eventuallyEq
  exact (ha.hasStrictFDerivAt' hd hn).localInverse_unique (Filter.Eventually.of_forall
    fun x ↦ chartEquiv.symm_apply_apply x)

theorem physicalFlux_analytic : ContDiff ℝ ω physicalFlux :=
  chartFlux_analytic.comp inverse_analytic

/-- Actual physical flux derivative, evaluated on the derivative of the chart. -/
theorem fderiv_physicalFlux_chart (Y W : State) :
    fderiv ℝ physicalFlux (chart Y) ((coeff Y).J.mulVec W) = (coeff Y).fluxJ.mulVec W := by
  have heq : physicalFlux ∘ chart = chartFlux := funext physicalFlux_chart
  have hd := congrArg (fun f : State → State ↦ fderiv ℝ f Y W) heq
  rw [fderiv_comp Y (physicalFlux_analytic.differentiable (by simp) _)
    (chart_deriv Y).differentiableAt, ContinuousLinearMap.comp_apply, fderiv_chart,
    fderiv_chartFlux] at hd
  exact hd

/-- The physical Jacobian acts on the three explicit characteristic columns with speeds -1,0,1. -/
theorem physical_characteristic_basis (Y W : State) :
    let k := coeff Y
    fderiv ℝ physicalFlux (chart Y) ((k.J * k.Rhat).mulVec W) =
      (k.J * k.Rhat).mulVec (Coeff.speeds.mulVec W) := by
  dsimp only
  have hr : (coeff Y).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds Y).1)
  rw [← Matrix.mulVec_mulVec, fderiv_physicalFlux_chart, Matrix.mulVec_mulVec,
    Coeff.flux_right_eigen _ hr, ← Matrix.mulVec_mulVec]

theorem inverseChart_statement (U : State) :
    MajdaGradientBlowup.X (MajdaGradientBlowup.psi U) (U 1) = U 0 :=
  Function.invFun_eq ((slice_bijective (U 1)).surjective (U 0))

/-- Identification with the independent inverse-by-slices definition used in the target. -/
theorem physicalFlux_eq_statement : physicalFlux = MajdaGradientBlowup.flux := by
  funext U
  obtain ⟨Y, rfl⟩ := chart_bijective.surjective U
  rw [physicalFlux_chart]
  have hψ : MajdaGradientBlowup.psi (chart Y) = Y 0 := Function.leftInverse_invFun
    (slice_bijective (Y 1)).injective (Y 0)
  unfold MajdaGradientBlowup.flux
  rw [hψ]
  rfl

theorem analyticFlux_statement : ContDiff ℝ ω MajdaGradientBlowup.flux := by
  rw [← physicalFlux_eq_statement]
  exact physicalFlux_analytic

def rightColumn (Y : State) (i : Fin 3) : State :=
  ((coeff Y).J * (coeff Y).Rhat).col i

theorem columns_independent (Y : State) : LinearIndependent ℝ (rightColumn Y) := by
  have hr : (coeff Y).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds Y).1)
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  intro h
  have he := congrArg Matrix.det (Coeff.left_right_physical (coeff Y) hr)
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at he
  exact zero_ne_one he

theorem column_eigen (Y : State) (i : Fin 3) :
    fderiv ℝ MajdaGradientBlowup.flux (chart Y) (rightColumn Y i) = MajdaGradientBlowup.speeds i • rightColumn Y i := by
  have h := physical_characteristic_basis Y (Pi.single i 1)
  have hd : Coeff.speeds.mulVec (Pi.single i (1 : ℝ)) =
      MajdaGradientBlowup.speeds i • Pi.single i 1 := by
    rw [Matrix.mulVec_single_one]
    ext j
    fin_cases i <;> fin_cases j <;> simp [Coeff.speeds, MajdaGradientBlowup.speeds, Matrix.col]
  dsimp only at h
  rw [Matrix.mulVec_single_one, hd, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    physicalFlux_eq_statement] at h
  exact h

theorem constantSpectrum_statement (U : State) :
    ∃ r : Fin 3 → State, LinearIndependent ℝ r ∧
      ∀ i, fderiv ℝ MajdaGradientBlowup.flux U (r i) = MajdaGradientBlowup.speeds i • r i := by
  obtain ⟨Y, rfl⟩ := chart_bijective.surjective U
  exact ⟨rightColumn Y, columns_independent Y, column_eigen Y⟩

theorem coeff_entry_analytic :
    ContDiff ℝ ω (fun Y ↦ (coeff Y).h) ∧ ContDiff ℝ ω (fun Y ↦ (coeff Y).a) ∧
      ContDiff ℝ ω (fun Y ↦ (coeff Y).b) := by
  have th : ContDiff ℝ ω Real.tanh := by
    have eqn : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
    rw [eqn]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x ↦ (Real.cosh_pos x).ne')
  have f (j : Fin 3) : ContDiff ℝ ω fun Y : State ↦ Y j := (pr j).contDiff
  exact ⟨contDiff_const.add (th.comp (f 0)), th.comp ((f 0).add (f 1)),
    th.comp ((f 0).sub (f 1))⟩

theorem matrix_entries_analytic (i j : Fin 3) :
    ContDiff ℝ ω (fun Y ↦ (coeff Y).J i j) ∧ ContDiff ℝ ω (fun Y ↦ (coeff Y).Rhat i j) ∧
    ContDiff ℝ ω (fun Y ↦ (coeff Y).L i j) := by
  obtain ⟨h, a, b⟩ := coeff_entry_analytic
  have s : ContDiff ℝ ω fun Y ↦ (coeff Y).s := a.add b
  have d : ContDiff ℝ ω fun Y ↦ (coeff Y).d := a.sub b
  have r : ContDiff ℝ ω fun Y ↦ (coeff Y).r := h.add s
  have hn (Y) : (coeff Y).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds Y).1)
  have one := (contDiff_const (c := (1 : ℝ)) (𝕜 := ℝ) (E := State) (n := ω)).div r hn
  have none := (contDiff_const (c := (-1 : ℝ)) (𝕜 := ℝ) (E := State) (n := ω)).div r hn
  have nh := h.neg.div r hn
  have sr := s.div r hn
  fin_cases i <;> fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | exact r | exact d | exact one | exact none | exact nh | exact sr |
          exact a.neg | exact b.neg | exact h.neg | apply contDiff_const

private theorem rightColumn_analytic (i : Fin 3) : ContDiff ℝ ω (fun Y ↦ rightColumn Y i) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ω (fun Y ↦ ∑ l : Fin 3, (coeff Y).J j l * (coeff Y).Rhat l i)
  exact ContDiff.sum (fun l _ ↦ (matrix_entries_analytic j l).1.mul
    (matrix_entries_analytic l i).2.1)

theorem strictLD_statement : MajdaGradientBlowup.StrictLDOn Set.univ MajdaGradientBlowup.flux := by
  intro z _
  let e : Fin 3 → State → State := fun i U ↦ rightColumn (chartEquiv.symm U) i
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, Set.Subset.rfl,
    fun i _ ↦ MajdaGradientBlowup.speeds i, e, ?_, ?_⟩
  · intro i
    exact ⟨contDiff_const.contDiffOn,
      (((rightColumn_analytic i).comp inverse_analytic).of_le (by simp)).contDiffOn⟩
  · intro U _
    obtain ⟨Y, rfl⟩ := chart_bijective.surjective U
    have he (i) : e i (chart Y) = rightColumn Y i := by
      change rightColumn (chartEquiv.symm (chartEquiv Y)) i = _
      rw [chartEquiv.symm_apply_apply]
    simp_rw [he]
    refine ⟨?_, columns_independent Y, fun i ↦ ⟨column_eigen Y i, by simp⟩⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact neg_one_lt_zero
    · exact zero_lt_one

private theorem jacobian_mulVec (U W : State) :
    (MajdaGradientBlowup.jacMatrix MajdaGradientBlowup.flux U).mulVec W = fderiv ℝ MajdaGradientBlowup.flux U W :=
  (fderiv ℝ MajdaGradientBlowup.flux U).toLinearMap.toMatrix'_mulVec W

private theorem jacobian_eigen (Y : State) :
    let k := coeff Y
    MajdaGradientBlowup.jacMatrix MajdaGradientBlowup.flux (chart Y) * (k.J * k.Rhat) =
      (k.J * k.Rhat) * Coeff.speeds := by
  dsimp only
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [← Matrix.mulVec_mulVec]
  rw [jacobian_mulVec, ← physicalFlux_eq_statement]
  simpa only [← Matrix.mulVec_mulVec] using physical_characteristic_basis Y (Pi.single i 1)

def symmetrizer (U : State) : Mat :=
  let L := (coeff (chartEquiv.symm U)).L
  L.transpose * L

theorem symmetrizer_statement :
    (∀ i j, ContDiff ℝ ∞ (fun U ↦ symmetrizer U i j)) ∧
      ∀ U, (symmetrizer U).PosDef ∧
        (symmetrizer U * MajdaGradientBlowup.jacMatrix MajdaGradientBlowup.flux U).IsSymm := by
  constructor
  · intro i j
    have ha : ContDiff ℝ ω (fun Y ↦ ∑ l : Fin 3, (coeff Y).L l i * (coeff Y).L l j) :=
      ContDiff.sum (fun l _ ↦ (matrix_entries_analytic l i).2.2.mul
        (matrix_entries_analytic l j).2.2)
    exact (ha.comp inverse_analytic).of_le le_top
  · intro U
    obtain ⟨Y, rfl⟩ := chart_bijective.surjective U
    let k := coeff Y
    let R := k.J * k.Rhat
    let A := MajdaGradientBlowup.jacMatrix MajdaGradientBlowup.flux (chart Y)
    have hS : symmetrizer (chart Y) = k.L.transpose * k.L := by
      change (coeff (chartEquiv.symm (chartEquiv Y))).L.transpose *
        (coeff (chartEquiv.symm (chartEquiv Y))).L = _
      rw [chartEquiv.symm_apply_apply]
    have hr : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds Y).1)
    have hLR : k.L * R = 1 := Coeff.left_right_physical k hr
    have hRL : R * k.L = 1 := mul_eq_one_comm.mp hLR
    have hAR : A * R = R * Coeff.speeds := jacobian_eigen Y
    have hA : A = R * Coeff.speeds * k.L := by
      calc A = A * (R * k.L) := by rw [hRL, Matrix.mul_one]
           _ = R * Coeff.speeds * k.L := by rw [← Matrix.mul_assoc, hAR]
    rw [hS]
    constructor
    · have hi : Function.Injective k.L.mulVec := by
        intro a b eqn
        have e := congrArg R.mulVec eqn
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec,
          Matrix.one_mulVec] at e
        exact e
      simpa using Matrix.PosDef.conjTranspose_mul_self k.L hi
    · change (k.L.transpose * k.L * A).IsSymm
      rw [hA]
      have he : k.L.transpose * k.L * (R * Coeff.speeds * k.L) =
          k.L.transpose * Coeff.speeds * k.L := by
        calc _ = k.L.transpose * (k.L * R) * Coeff.speeds * k.L := by simp [Matrix.mul_assoc]
             _ = _ := by rw [hLR, Matrix.mul_one]
      rw [he]
      have hd : Coeff.speeds.transpose = Coeff.speeds := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      change (k.L.transpose * Coeff.speeds * k.L).transpose = _
      simp [Matrix.transpose_mul, hd, Matrix.mul_assoc]

def phi (p : State) := p 0 * p 1 + 4 * p 0 * p 2 + p 1 * p 2

theorem modal_quadratic (k : Coeff) (W : State) :
    phi (k.Lhat.mulVec W) =
      k.r * (k.s * W 1 ^ 2 + W 1 * W 2 - k.r * W 0 ^ 2) := by
  simp [phi, Coeff.Lhat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Coeff.r]
  ring

theorem pde_jacobian_minor (k : Coeff) (hr : k.r ≠ 0) (W : State) :
    W 0 * (-(k.B.mulVec W) 1) - (-(k.B.mulVec W) 0) * W 1 =
      phi (k.Lhat.mulVec W) / k.r ^ 2 := by
  rw [modal_quadratic]
  simp [Coeff.B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  field_simp [hr]
  ring

theorem second_derivative_P (x : ℝ) : deriv (deriv P) x = 1 / Real.cosh x ^ 2 := by
  have hP : deriv P = Real.tanh := funext fun y ↦ (hasDerivAt_P y).deriv
  have hT : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [hP, hT, ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').deriv]
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

theorem second_derivative_H (x : ℝ) : deriv (deriv H) x = 1 / Real.cosh x ^ 2 := by
  have he : deriv H = (fun _ : ℝ ↦ 4) + deriv P := by
    funext y
    change deriv H y = 4 + deriv P y
    rw [(hasDerivAt_H y).deriv, (hasDerivAt_P y).deriv]
  rw [he]
  change deriv (fun t ↦ 4 + deriv P t) x = _
  rw [deriv_const_add, second_derivative_P]

/-- The actual initial projection equals the frozen basis on the whole initial plane ψ = 0. -/
theorem initial_projection (y z : ℝ) :
    (coeff ![0, y, z]).Lhat * (coeff 0).Rhat = 1 := by
  have he : (coeff ![0, y, z]).Lhat = (coeff 0).Lhat := by
    simp [Coeff.Lhat, coeff, Coeff.r, Coeff.s]
  rw [he]
  exact Coeff.left_right _ (ne_of_gt (lt_trans zero_lt_one (chart_r_bounds 0).1))

end MajdaGradientBlowup.Geometry
