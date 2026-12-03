import MajdaGradientBlowup.Proofs.SobolevDatumPaper
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The Fourier norm in v10 Definition 2.1 at s=2. Mathlib's Fourier character is e^{-2πixξ};
the 2π factors in the second-derivative estimate are fixed uniformly in the localization center. -/
noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap Interval

namespace MajdaGradientBlowup.Proofs.SobolevDatum

def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

def spectralDensity (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1+ξ^2)^2 * ‖𝓕 (complexify f) ξ‖^2

/-- Squaring the localized Fourier norm commutes with testing for a finite uniform bound.
The integrability clauses preclude totalized integrals being zero when not integrable. -/
def MemFourierH2ul {m : ℕ} (χ : ℝ → ℝ) (f : ℝ → State m) : Prop :=
  ∃ B : ℝ, ∀ y : ℝ,
    (∀ i, Integrable (complexify (localComponent χ f y i)) ∧
      MemLp (complexify (localComponent χ f y i)) 2 volume ∧
      Integrable (spectralDensity (localComponent χ f y i))) ∧
    ∑ i, (∫ ξ, spectralDensity (localComponent χ f y i) ξ) ≤ B

private theorem complex_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (complexify f) = complexify (deriv f) := by
  funext x
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt).deriv

/-- Two differentiations in Fourier space and the Plancherel identity control the
physical second derivative of every compactly supported smooth scalar function. -/
theorem fourier_controls_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hw : Integrable (spectralDensity f)) :
    (∫ x, (deriv (deriv f) x)^2) ≤ (2*Real.pi)^4 * ∫ ξ, spectralDensity f ξ := by
  let g := complexify f
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hgs : HasCompactSupport g := hc.comp_left (g := Complex.ofRealCLM) (by simp)
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hg'' := (contDiff_infty_iff_deriv.mp hg').2
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgs
  have hgi' : Integrable (deriv g) volume := hg'.continuous.integrable_of_hasCompactSupport hgs.deriv
  have hgi'' : Integrable (deriv (deriv g)) volume := hg''.continuous.integrable_of_hasCompactSupport hgs.deriv.deriv
  have hfour₁ := Real.fourier_deriv hgi (hg.differentiable (by simp)) hgi'
  have hfour₂ := Real.fourier_deriv hgi' (hg'.differentiable (by simp)) hgi''
  have step (ξ : ℝ) :
      ‖𝓕 (deriv (deriv g)) ξ‖^2 ≤ (2*Real.pi)^4 * spectralDensity f ξ := by
    rw [hfour₂,hfour₁]
    simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le]
    norm_num only [Complex.norm_ofNat]
    unfold spectralDensity
    change _ ≤ (2*Real.pi)^4 * ((1+ξ^2)^2 * ‖𝓕 g ξ‖^2)
    have habs : |ξ|^4=ξ^4 := by
      calc
        _ = (|ξ|^2)^2 := by ring
        _ = (ξ^2)^2 := by rw [sq_abs]
        _ = _ := by ring
    have hh : ξ^4 ≤ (1+ξ^2)^2 := by nlinarith [sq_nonneg ξ]
    have hnew := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖𝓕 g ξ‖)
    calc
      _ = (2*Real.pi)^4*(ξ^4*‖𝓕 g ξ‖^2) := by ring_nf; rw [habs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnew (by positivity)
  let W : 𝓢(ℝ,ℂ) := hgs.deriv.deriv.toSchwartzMap hg''
  have hp := SchwartzMap.integral_norm_sq_fourier W
  change (∫ ξ, ‖𝓕 (deriv (deriv g)) ξ‖^2) = ∫ x, ‖deriv (deriv g) x‖^2 at hp
  have hreal : deriv (deriv g) = complexify (deriv (deriv f)) := by
    rw [show deriv g=complexify (deriv f) from complex_deriv (hf.differentiable (by simp))]
    exact complex_deriv ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp))
  have e : (fun x ↦ ‖deriv (deriv g) x‖^2) = (fun x ↦ (deriv (deriv f) x)^2) := by
    funext x
    rw [hreal]
    simp [complexify]
  rw [e] at hp
  rw [←hp,←integral_const_mul]
  apply integral_mono _ (hw.const_mul _) step
  exact ((𝓕 W).memLp 2 volume).norm.integrable_sq

/-- With the Fourier weight (1+ξ²) on each localized component, uniformly local H²
membership is impossible for the very same datum. -/
theorem not_memFourierH2ul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hflat : χ =ᶠ[𝓝 0] (fun _ ↦ 1)) :
    ¬MemFourierH2ul χ datum := by
  rintro ⟨B,hB⟩
  apply no_uniform_second hflat
  refine ⟨(2*Real.pi)^4*B,fun y ↦ ?_⟩
  let f := localComponent χ datum y (2:Fin 3)
  have hs : ContDiff ℝ ∞ f :=
    (hχ.comp (contDiff_id.sub contDiff_const)).mul (contDiff_pi.mp Datum.smooth_datum 2)
  have hcs : HasCompactSupport (fun x ↦ χ (x-y)) := by
    simpa only [Function.comp_def,Homeomorph.coe_addRight,sub_eq_add_neg] using
      hc.comp_homeomorph (Homeomorph.addRight (-y))
  have hcf : HasCompactSupport f := hcs.mul_right
  have hfi : Integrable (spectralDensity f) := ((hB y).1 2).2.2
  let W (i : Fin 3) : ℝ := ∫ ξ, spectralDensity (localComponent χ datum y i) ξ
  have hsum : (∑ i : Fin 3, W i) ≤ B := (hB y).2
  have hpos (i : Fin 3) : 0 ≤ W i :=
    integral_nonneg (fun ξ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have one : W 2 ≤ B := (Finset.single_le_sum (f := W) (fun i _ ↦ hpos i) (Finset.mem_univ 2)).trans hsum
  have hd : ContDiff ℝ ∞ (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2
  have hsupp : HasCompactSupport (fun x ↦ (deriv (deriv f) x)^2) := by
    exact hcf.deriv.deriv.comp_left (g := fun z : ℝ ↦ z^2) (by norm_num)
  refine ⟨(hd.continuous.pow 2).integrable_of_hasCompactSupport hsupp,?_⟩
  exact (fourier_controls_second hs hcf hfi).trans (mul_le_mul_of_nonneg_left one (by positivity))

theorem datum_not_mem_paper_fourier_H2ul : ¬ MemFourierH2ul cutoff datum := by
  apply not_memFourierH2ul Datum.cutoff_smooth
  · simpa using translated_cutoff_compact 0
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with x hx
    have h : |x| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    exact Datum.cutoff_plateau h.le

end MajdaGradientBlowup.Proofs.SobolevDatum
