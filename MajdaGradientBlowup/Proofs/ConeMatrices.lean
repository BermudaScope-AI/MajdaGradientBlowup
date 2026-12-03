import MajdaGradientBlowup.Proofs.Statement
import MajdaGradientBlowup.Proofs.ConeEnergy
import Mathlib.Tactic.FinCases

/-! Specialization of the backward-cone argument to the paper's physical flux. -/
noncomputable section
open Set MajdaGradientBlowup
open scoped Topology ContDiff BigOperators
namespace MajdaGradientBlowup.Proofs.ConeEnergy

private def component {m : ℕ} (i : Fin m) : State m →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The physical matrix quadratic forms in the finite-dimensional maximum norm. -/
def matrixForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : State m →L[ℝ] State m →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • ((component i).smulRight (component j))

theorem matrixForm_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (w v : State m) :
    matrixForm M w v = dotProduct w (M.mulVec v) := by
  simp [matrixForm,component,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

private theorem scalar_smooth {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State m → ℝ} (hf : ContDiff ℝ 1 f) (b : E) :
    ContDiff ℝ 1 (fun U ↦ f U • b) :=
  hf.smul (contDiff_const (c := b))

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
theorem matrixForm_smooth {m : ℕ} (M : State m → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, ContDiff ℝ 1 (fun U ↦ M U i j)) :
    ContDiff ℝ 1 (fun U ↦ matrixForm (M U)) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact scalar_smooth (h i j) ((component i).smulRight (component j))

theorem form_symmetry {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (h : M.IsSymm) (x y : State m) :
    matrixForm M x y = matrixForm M y x := by
  rw [matrixForm_apply,matrixForm_apply]
  simpa only [h.eq] using Matrix.dotProduct_transpose_mulVec M x y

theorem jac_apply (U w : V) :
    (MajdaGradientBlowup.jacMatrix flux U).mulVec w = fderiv ℝ flux U w :=
  (fderiv ℝ flux U).toLinearMap.toMatrix'_mulVec w

private theorem spatialGram_flux (Y : V) :
    let L := (Geometry.coeff Y).L
    Geometry.symmetrizer (Geometry.chart Y) * MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y) =
      L.transpose * (Geometry.Coeff.speeds * L) := by
  dsimp only
  let k := Geometry.coeff Y
  let R := k.J*k.Rhat
  let A := MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y)
  have hS : Geometry.symmetrizer (Geometry.chart Y) = k.L.transpose*k.L := by
    change (Geometry.coeff (Geometry.chartEquiv.symm (Geometry.chartEquiv Y))).L.transpose *
      (Geometry.coeff (Geometry.chartEquiv.symm (Geometry.chartEquiv Y))).L = _
    rw [Geometry.chartEquiv.symm_apply_apply]
  have hr : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Geometry.chart_r_bounds Y).1)
  have hLR : k.L*R=1 := Geometry.Coeff.left_right_physical _ hr
  have hRL : R*k.L=1 := mul_eq_one_comm.mp hLR
  have hAR : A*R=R*Geometry.Coeff.speeds := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [←Matrix.mulVec_mulVec]
    change A.mulVec (R.mulVec _) = R.mulVec (Geometry.Coeff.speeds.mulVec _)
    rw [show A = MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y) from rfl,jac_apply,
      ←Geometry.physicalFlux_eq_statement]
    exact Geometry.physical_characteristic_basis Y _
  have hA : A=R*Geometry.Coeff.speeds*k.L := by
    calc A = A*(R*k.L) := by rw [hRL,Matrix.mul_one]
         _ = R*Geometry.Coeff.speeds*k.L := by rw [←Matrix.mul_assoc,hAR]
  change Geometry.symmetrizer (Geometry.chart Y) * A = k.L.transpose * (Geometry.Coeff.speeds * k.L)
  rw [hS,hA]
  calc _ = k.L.transpose * (k.L*R) * Geometry.Coeff.speeds*k.L := by simp [Matrix.mul_assoc]
       _ = _ := by rw [hLR,Matrix.mul_one,Matrix.mul_assoc]

theorem physical_boundary_signs (U w : V) :
    0 ≤ dotProduct w ((Geometry.symmetrizer U).mulVec w) +
      dotProduct w ((Geometry.symmetrizer U * MajdaGradientBlowup.jacMatrix flux U).mulVec w) ∧
    0 ≤ dotProduct w ((Geometry.symmetrizer U).mulVec w) -
      dotProduct w ((Geometry.symmetrizer U * MajdaGradientBlowup.jacMatrix flux U).mulVec w) := by
  obtain ⟨Y,rfl⟩ := Geometry.chart_bijective.surjective U
  let L := (Geometry.coeff Y).L
  have hs : Geometry.symmetrizer (Geometry.chart Y) = L.transpose * L := by
    change (Geometry.coeff (Geometry.chartEquiv.symm (Geometry.chartEquiv Y))).L.transpose *
      (Geometry.coeff (Geometry.chartEquiv.symm (Geometry.chartEquiv Y))).L = _
    rw [Geometry.chartEquiv.symm_apply_apply]
  have hB := spatialGram_flux Y
  change Geometry.symmetrizer (Geometry.chart Y) * MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y) =
    L.transpose * (Geometry.Coeff.speeds * L) at hB
  rw [hB,hs]
  simp only [←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  let z := L.mulVec w
  change 0 ≤ dotProduct z z + dotProduct (Geometry.Coeff.speeds.mulVec z) z ∧
    0 ≤ dotProduct z z - dotProduct (Geometry.Coeff.speeds.mulVec z) z
  simp [Geometry.Coeff.speeds,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  constructor <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]

end MajdaGradientBlowup.Proofs.ConeEnergy
