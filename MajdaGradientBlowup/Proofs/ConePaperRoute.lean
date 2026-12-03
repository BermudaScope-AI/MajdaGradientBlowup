import MajdaGradientBlowup.Proofs.ConeGeneral
import Mathlib.LinearAlgebra.Eigenspace.Matrix

noncomputable section
open Set MajdaGradientBlowup
open scoped Topology ContDiff BigOperators
namespace MajdaGradientBlowup.Proofs.ConeEnergy

/-- Spectrum of the physical Jacobian in exactly the sense used in Lemma 2.5. -/
theorem physical_spectrum_eq (U : V) :
    spectrum ℝ (PaperFrozen.jacobian flux U) = range MajdaGradientBlowup.speeds := by
  obtain ⟨Y,rfl⟩ := Geometry.chart_bijective.surjective U
  let k := Geometry.coeff Y
  let R := k.J*k.Rhat
  let A := MajdaGradientBlowup.jacMatrix flux (Geometry.chart Y)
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
  let g : Geometry.Matˣ := ⟨R,k.L,hRL,hLR⟩
  have hspec : spectrum ℝ (R*Geometry.Coeff.speeds*k.L)=spectrum ℝ Geometry.Coeff.speeds :=
    spectrum.units_conjugate (R := ℝ) (u := g) (a := Geometry.Coeff.speeds)
  have hdiag : Geometry.Coeff.speeds = Matrix.diagonal MajdaGradientBlowup.speeds := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change spectrum ℝ A = _
  rw [hA,hspec,hdiag,spectrum_diagonal]

/-- The explicit construction discharges every hypothesis of the manuscript's
general uniqueness lemma. This is the specialization cited in Section 8. -/
theorem physical_unique_via_lemma25 {T : ℝ} (hT : 0<T) {φ : ℝ → V} {u v : Field 3}
    (hu : MajdaGradientBlowup.Proofs.C1SolutionOn univ flux φ u (Icc 0 T))
    (hv : MajdaGradientBlowup.Proofs.C1SolutionOn univ flux φ v (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  apply lemma25 (F := flux) (Geometry.analyticFlux_statement.of_le le_top)
    Geometry.symmetrizer Geometry.symmetrizer_statement.1
    (fun U ↦ (Geometry.symmetrizer_statement.2 U).1)
    (fun U ↦ (Geometry.symmetrizer_statement.2 U).2) _ hT hu hv
  intro U
  rw [physical_spectrum_eq]
  rintro μ ⟨i,rfl⟩
  fin_cases i <;> norm_num [MajdaGradientBlowup.speeds,Set.mem_Icc]

end MajdaGradientBlowup.Proofs.ConeEnergy

