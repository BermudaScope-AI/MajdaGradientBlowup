import MajdaGradientBlowup.Proofs.ConeMatrices
import MajdaGradientBlowup.Proofs.ConeSpectral
import MajdaGradientBlowup.Proofs.ConeSystem

/-! The general backward-cone uniqueness statement of v10 Lemma 2.5. -/
noncomputable section
open Set MajdaGradientBlowup
open scoped ContDiff Topology
namespace MajdaGradientBlowup.Proofs.ConeEnergy

private theorem compact_matrix_coercivity {m : ℕ}
    {s : State m → Matrix (Fin m) (Fin m) ℝ}
    (hs : ContDiff ℝ 1 (fun U ↦ matrixForm (s U))) (hp : ∀ U, (s U).PosDef)
    (K : Set (State m)) (hK : IsCompact K) :
    ∃ a : ℝ, 0 < a ∧ ∀ U ∈ K, ∀ w, a * ‖w‖^2 ≤ matrixForm (s U) w w := by
  let q : State m × State m → ℝ := fun p ↦ matrixForm (s p.1) p.2 p.2
  have hc : Continuous q :=
    (((hs.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hpos (p : State m × State m) (h : p ∈ K ×ˢ Metric.sphere 0 1) : 0 < q p := by
    have hnorm : ‖p.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using h.2
    have hn : p.2 ≠ 0 := by intro h0; simp [h0] at hnorm
    simpa [q,matrixForm_apply] using (hp p.1).dotProduct_mulVec_pos hn
  obtain ⟨a,ha,hmin⟩ := (hK.prod (isCompact_sphere (0:State m) 1)).exists_forall_le'
    hc.continuousOn hpos
  refine ⟨a,ha,?_⟩
  intro U hU w
  by_cases h0 : w=0
  · simp [h0]
  let z := (‖w‖⁻¹ : ℝ) • w
  have hzn : ‖z‖=1 := norm_smul_inv_norm h0
  have hz : z ∈ Metric.sphere 0 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hzn
  have h := hmin (U,z) ⟨hU,hz⟩
  change a ≤ matrixForm (s U) z z at h
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have he : matrixForm (s U) z z = (‖w‖^2)⁻¹ * matrixForm (s U) w w := by
    simp [z,map_smul,smul_eq_mul,pow_two,mul_assoc]
  rw [he] at h
  have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)
  calc a * ‖w‖^2 ≤ ((‖w‖^2)⁻¹ * matrixForm (s U) w w) * ‖w‖^2 := hmul
       _ = _ := by field_simp

/-- Lemma 2.5. The real spectrum bound is imposed on the actual physical
Jacobian. The comparison of the two jointly C¹ solutions includes both endpoints. -/
theorem lemma25 {m : ℕ} {F : State m → State m} (hF : ContDiff ℝ ∞ F)
    (S : State m → Matrix (Fin m) (Fin m) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun U ↦ S U i j))
    (hpos : ∀ U, (S U).PosDef)
    (hSA : ∀ U, (S U * PaperFrozen.jacobian F U).IsSymm)
    (hspeed : ∀ U, spectrum ℝ (PaperFrozen.jacobian F U) ⊆ Icc (-1:ℝ) 1)
    {T : ℝ} (_hT : 0<T) {φ : ℝ → State m} {u v : Field m}
    (hu : MajdaGradientBlowup.Proofs.C1SolutionOn univ F φ u (Icc 0 T))
    (hv : MajdaGradientBlowup.Proofs.C1SolutionOn univ F φ v (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  let A := PaperFrozen.jacobian F
  let B := fun U ↦ S U*A U
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hS1 : ∀ i j, ContDiff ℝ 1 (fun U ↦ S U i j) := fun i j ↦ (hS i j).of_le (by simp)
  have hAm (i j : Fin m) : ContDiff ℝ 1 (fun U ↦ A U i j) := by
    have hd : ContDiff ℝ 1 (fun U ↦ fderiv ℝ F U (Pi.single j (1:ℝ))) :=
      (hF2.fderiv_right (by decide : 1 + (1 : ℕ∞ω) ≤ 2)).clm_apply contDiff_const
    exact (contDiff_pi.mp hd) i
  have hBm (i j : Fin m) : ContDiff ℝ 1 (fun U ↦ B U i j) := by
    change ContDiff ℝ 1 (fun U ↦ ∑ k : Fin m, S U i k * A U k j)
    exact ContDiff.sum fun k _ ↦ (hS1 i k).mul (hAm k j)
  have hSform := matrixForm_smooth S hS1
  apply quasilinear_equality hF2 (fun U ↦ matrixForm (S U)) (fun U ↦ matrixForm (B U))
    hSform (matrixForm_smooth B hBm) _ _ _ (compact_matrix_coercivity hSform hpos) _ hu hv
  · intro U x y
    apply form_symmetry
    change (S U).transpose = S U
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hpos U).1
  · intro U x y
    exact form_symmetry (hSA U) x y
  · intro U x y
    rw [matrixForm_apply,matrixForm_apply]
    have hAy : (A U).mulVec y = fderiv ℝ F U y := (fderiv ℝ F U).toLinearMap.toMatrix'_mulVec y
    change dotProduct x (((S U) * A U).mulVec y) = _
    rw [←Matrix.mulVec_mulVec,hAy]
  · intro U w
    simpa only [matrixForm_apply] using spectral_boundary (A U) (S U) (hpos U) (hSA U) (hspeed U) w

end MajdaGradientBlowup.Proofs.ConeEnergy

