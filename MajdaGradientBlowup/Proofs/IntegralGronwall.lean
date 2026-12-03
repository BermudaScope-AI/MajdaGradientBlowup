import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integral Grönwall in the form used on the exterior supremum in (R73). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace MajdaGradientBlowup.Proofs.PaperRoute

theorem zero_of_integral_gronwall {m : ℝ → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hm : IntervalIntegrable m volume 0 T)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (hbound : ∀ t ∈ Icc 0 T, m t ≤ C * (∫ s in 0..t, m s)) :
    ∀ t ∈ Icc 0 T, m t = 0 := by
  let H := fun t ↦ ∫ s in 0..t, m s
  have hHcont : ContinuousOn H (Icc 0 T) := by
    simpa only [H, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hm left_mem_uIcc
  let clamp := fun t : ℝ ↦ max 0 (min T t)
  have hclamp (t : ℝ) : clamp t ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have hclamp_eq (t : ℝ) (ht : t ∈ Icc 0 T) : clamp t = t := by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let g := fun t ↦ C * H (clamp t)
  have hg : Continuous g := continuous_const.mul
    (hHcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp)
  let M := fun t ↦ ∫ s in 0..t, g s
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 T) : H t ≤ M t := by
    have hmt : IntervalIntegrable m volume 0 t := hm.mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2)
    apply intervalIntegral.integral_mono_on ht.1 hmt (hg.intervalIntegrable _ _)
    intro s hs
    have hi : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    simpa only [g,hclamp_eq s hi] using hbound s hi
  have hM (t : ℝ) : HasDerivAt M (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hcont : Continuous M := continuous_iff_continuousAt.mpr (fun t ↦ (hM t).continuousAt)
  have hzero : M 0 = 0 := by simp [M]
  have hG := le_gronwallBound_of_liminf_deriv_right_le (f := M) (f' := g)
    (δ := 0) (K := C) (ε := 0) (a := 0) (b := T) hcont.continuousOn
    (fun t _ _ hb ↦ (hM t).hasDerivWithinAt.liminf_right_slope_le hb)
    hzero.le (fun t ht ↦ by
      have hmem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      have hh := mul_le_mul_of_nonneg_left (hcomp t hmem) hC
      simpa only [g,hclamp_eq t hmem,add_zero] using hh)
  intro t ht
  have hMt : M t ≤ 0 := by simpa only [gronwallBound_ε0_δ0] using hG t ht
  have hHt : H t ≤ 0 := (hcomp t ht).trans hMt
  have hle : m t ≤ 0 := (hbound t ht).trans (mul_nonpos_of_nonneg_of_nonpos hC hHt)
  exact le_antisymm hle (hpos t ht)

end MajdaGradientBlowup.Proofs.PaperRoute
