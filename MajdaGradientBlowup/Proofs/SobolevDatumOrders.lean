import MajdaGradientBlowup.Proofs.SobolevDatumFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap

namespace MajdaGradientBlowup.Proofs.SobolevDatum

/-- Squared Fourier norm with real differentiation order s in Definition 2.1. -/
def spectralDensityAt (s : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1+ξ^2)^s * ‖𝓕 (complexify f) ξ‖^2

def MemFourierHsul {m : ℕ} (s : ℝ) (χ : ℝ → ℝ) (f : ℝ → State m) : Prop :=
  ∃ B : ℝ, ∀ y : ℝ,
    (∀ i, Integrable (complexify (localComponent χ f y i)) ∧
      MemLp (complexify (localComponent χ f y i)) 2 volume ∧
      Integrable (spectralDensityAt s (localComponent χ f y i))) ∧
    ∑ i, (∫ ξ, spectralDensityAt s (localComponent χ f y i) ξ) ≤ B

private theorem density_le {s : ℝ} (hs : 2 ≤ s) (f : ℝ → ℝ) (ξ : ℝ) :
    spectralDensity f ξ ≤ spectralDensityAt s f ξ := by
  have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+ξ^2 by linarith [sq_nonneg ξ]) hs
  have h' : (1+ξ^2)^2 ≤ (1+ξ^2)^s := by
    simpa only [Real.rpow_ofNat] using h
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

theorem fourierH2ul_of_order_ge_two {m : ℕ} {s : ℝ} {χ : ℝ → ℝ} {f : ℝ → State m}
    (hs : 2 ≤ s) (h : MemFourierHsul s χ f) : MemFourierH2ul χ f := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun y ↦ ?_⟩
  obtain ⟨hint,hsum⟩ := hB y
  have hI (i : Fin m) : Integrable (spectralDensity (localComponent χ f y i)) := by
    let g := localComponent χ f y i
    have hhat : Continuous (𝓕 (complexify g)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hint i).1
    have hweight : Continuous (fun ξ : ℝ ↦ (1+ξ^2)^2) := by fun_prop
    exact (hint i).2.2.mono_nonneg (hweight.mul (hhat.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall (fun ξ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Eventually.of_forall (density_le hs g))
  refine ⟨fun i ↦ ⟨(hint i).1,(hint i).2.1,hI i⟩,le_trans ?_ hsum⟩
  exact Finset.sum_le_sum (fun i _ ↦ integral_mono (hI i) (hint i).2.2 (density_le hs _))

/-- All s≥2, in particular all integers satisfying the original one-dimensional Sobolev
threshold, are excluded by the same actual Fourier and one-period mass argument. -/
theorem datum_not_mem_paper_fourier_Hsul {s : ℝ} (hs : 2 ≤ s) :
    ¬MemFourierHsul s cutoff datum :=
  fun h ↦ datum_not_mem_paper_fourier_H2ul (fourierH2ul_of_order_ge_two hs h)

end MajdaGradientBlowup.Proofs.SobolevDatum
