import MajdaGradientBlowup.Proofs.ConeMatrices
import MajdaGradientBlowup.Proofs.NonRich

/-! The arbitrary constant positive diagonal weights of Proposition 4.2(iv). -/
noncomputable section
open MajdaGradientBlowup MajdaGradientBlowup.Geometry
open scoped Topology ContDiff BigOperators
namespace MajdaGradientBlowup.Proofs.Weights

def coframe (U : V) := (coeff (chartEquiv.symm U)).L
def symmetrizer (w : Fin 3 → ℝ) (U : V) : Mat :=
  (coframe U).transpose * Matrix.diagonal w * coframe U

theorem weighted_smooth (w : Fin 3 → ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun U ↦ symmetrizer w U i j) := by
  have h (l k : Fin 3) : ContDiff ℝ ∞ (fun U ↦ coframe U l k) :=
    (((matrix_entries_analytic l k).2.2.comp inverse_analytic).of_le le_top)
  change ContDiff ℝ ∞ (fun U ↦ ∑ k : Fin 3, ((coframe U).transpose * Matrix.diagonal w) i k *
    coframe U k j)
  apply ContDiff.sum
  intro k _
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  exact ((h k i).mul contDiff_const).mul (h k j)

theorem weighted_positive_symmetric (w : Fin 3 → ℝ) (hw : ∀ i, 0<w i) (U : V) :
    (symmetrizer w U).PosDef ∧ (symmetrizer w U * MajdaGradientBlowup.jacMatrix flux U).IsSymm := by
  obtain ⟨Y,rfl⟩ := chart_bijective.surjective U
  let k := coeff Y
  let R := k.J*k.Rhat
  let A := MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y)
  have he : coframe (Geometry.chart Y) = k.L := by
    change (coeff (chartEquiv.symm (chartEquiv Y))).L = _
    rw [Equiv.symm_apply_apply]
  have hLR : k.L*R=1 := Coeff.left_right_physical k ((zero_lt_one.trans (chart_r_bounds _).1).ne')
  have hRL : R*k.L=1 := mul_eq_one_comm.mp hLR
  have hAR : A*R=R*Coeff.speeds := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [←Matrix.mulVec_mulVec]
    change A.mulVec (R.mulVec _) = R.mulVec (Coeff.speeds.mulVec _)
    rw [show A=MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y) from rfl,ConeEnergy.jac_apply,
      ←physicalFlux_eq_statement]
    exact physical_characteristic_basis Y _
  have hA : A=R*Coeff.speeds*k.L := by
    calc A = A*(R*k.L) := by rw [hRL,Matrix.mul_one]
         _ = _ := by rw [←Matrix.mul_assoc,hAR]
  have hi : Function.Injective k.L.mulVec := by
    intro x y h
    have e := congrArg R.mulVec h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hRL,Matrix.one_mulVec,Matrix.one_mulVec] at e
  simp only [symmetrizer,he]
  constructor
  · simpa using (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hi
  · change (k.L.transpose * Matrix.diagonal w * k.L * A).IsSymm
    have hLA : k.L*A=Coeff.speeds*k.L := by
      rw [hA,←Matrix.mul_assoc,←Matrix.mul_assoc,hLR,Matrix.one_mul]
    have H : k.L.transpose * Matrix.diagonal w * k.L * A =
        k.L.transpose * (Matrix.diagonal w * Coeff.speeds) * k.L := by
      rw [Matrix.mul_assoc,hLA]
      simp only [Matrix.mul_assoc]
    rw [H]
    have hd : Coeff.speeds = Matrix.diagonal MajdaGradientBlowup.speeds := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hd, Matrix.diagonal_mul_diagonal]
    simp [Matrix.IsSymm,Matrix.transpose_mul,Matrix.mul_assoc]

end MajdaGradientBlowup.Proofs.Weights
