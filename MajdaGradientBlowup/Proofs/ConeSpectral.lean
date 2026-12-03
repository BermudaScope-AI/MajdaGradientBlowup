import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! The square-root conjugation and spectral boundary signs in v10 Lemma 2.5. -/
noncomputable section
open Set
open scoped MatrixOrder
namespace MajdaGradientBlowup.Proofs.ConeEnergy

/-- Every matrix with positive-definite symmetrizer and spectrum in [-1,1]
satisfies E±Q≥0. We use the same symmetric similarity transform as the paper. -/
theorem spectral_boundary {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (hSA : (S*A).IsSymm) (hsp : spectrum ℝ A ⊆ Icc (-1:ℝ) 1) (w : Fin n → ℝ) :
    0 ≤ dotProduct w (S.mulVec w) + dotProduct w ((S*A).mulVec w) ∧
    0 ≤ dotProduct w (S.mulVec w) - dotProduct w ((S*A).mulVec w) := by
  classical
  let P := CFC.sqrt S
  have hPP : P*P=S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hPS : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1
  have hP : IsUnit P := (isUnit_pow_iff (n := 2) (by decide)).mp <| by
    simpa only [pow_two,hPP] using hS.isUnit
  let u := hP.unit
  let F : Matrix (Fin n) (Fin n) ℝ := u.val
  let V : Matrix (Fin n) (Fin n) ℝ := u.inv
  have hu : F=P := hP.unit_spec
  have hVF : V*F = 1 := u.inv_val
  have hFV : F*V = 1 := u.val_inv
  have huS : F.conjTranspose * F = S := by rw [hu,hPS.eq,hPP]
  have hvu : V.conjTranspose * F.conjTranspose = 1 := by
    rw [←Matrix.conjTranspose_mul,hFV,Matrix.conjTranspose_one]
  let C : Matrix (Fin n) (Fin n) ℝ := F*A*V
  have hconj : C = V.conjTranspose * (S*A) * V := by
    calc C = 1 * C := by simp
         _ = (V.conjTranspose * F.conjTranspose)*C := by rw [hvu]
         _ = _ := by rw [←huS]; simp only [C,mul_assoc]
  have hHerm : C.IsHermitian := by
    rw [hconj]
    apply Matrix.isHermitian_conjTranspose_mul_mul
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hSA.eq
  have hspec : spectrum ℝ C = spectrum ℝ A := spectrum.units_conjugate (R := ℝ) (u := u)
  have hm : C ≤ 1 := CFC.le_one (R := ℝ)
    (fun x hx ↦ (hsp (hspec ▸ hx)).2) hHerm
  have hp : (-1 : Matrix (Fin n) (Fin n) ℝ) ≤ C := by
    simpa using algebraMap_le_of_le_spectrum (r := (-1:ℝ)) (a := C)
      (fun x hx ↦ (hsp (hspec ▸ hx)).1) hHerm
  have hBaseP : ((1:Matrix (Fin n) (Fin n) ℝ)+C).PosSemidef := by
    simpa only [sub_neg_eq_add,add_comm] using Matrix.le_iff.mp hp
  have hBaseM : ((1:Matrix (Fin n) (Fin n) ℝ)-C).PosSemidef := Matrix.le_iff.mp hm
  have hCprod : F.conjTranspose*C*F=S*A := by
    dsimp only [C]
    rw [←huS]
    simp only [mul_assoc,hVF,mul_one]
  have hplus : (S + S*A).PosSemidef := by
    simpa only [mul_add,add_mul,mul_one,huS,hCprod] using hBaseP.conjTranspose_mul_mul_same F
  have hminus : (S - S*A).PosSemidef := by
    simpa only [mul_sub,sub_mul,mul_one,huS,hCprod] using hBaseM.conjTranspose_mul_mul_same F
  constructor
  · simpa [Matrix.add_mulVec,dotProduct_add] using hplus.dotProduct_mulVec_nonneg w
  · simpa [Matrix.sub_mulVec,dotProduct_sub] using hminus.dotProduct_mulVec_nonneg w

end MajdaGradientBlowup.Proofs.ConeEnergy

