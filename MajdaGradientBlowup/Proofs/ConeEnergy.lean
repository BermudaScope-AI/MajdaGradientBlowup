import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! Backward-cone energy estimates for v10, Lemma 2.5. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Interval Topology

namespace MajdaGradientBlowup.Proofs.ConeEnergy

/-- The endpoints and the actual (oriented) Lebesgue integral used in the manuscript. -/
def left (T X t : ℝ) : ℝ := X - (T - t)
def right (T X t : ℝ) : ℝ := X + (T - t)
def mass (e : ℝ → ℝ → ℝ) (T X t : ℝ) : ℝ :=
  ∫ x in left T X t..right T X t, e t x

theorem left_le_right {T t : ℝ} (ht : t ≤ T) (X : ℝ) : left T X t ≤ right T X t := by
  unfold left right
  linarith

/-- In the eigenframe of the constructed flux, E = |Lw|₂², Q = (Lw)ᵀ Λ (Lw).
These are the two boundary signs in the cone calculation. -/
theorem frame_boundary {n : ℕ} (speed z : Fin n → ℝ)
    (hs : ∀ i, speed i ∈ Icc (-1 : ℝ) 1) :
    (0 ≤ (∑ i, z i ^ 2) + ∑ i, speed i * z i ^ 2) ∧
      0 ≤ (∑ i, z i ^ 2) - ∑ i, speed i * z i ^ 2 := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa [add_mul] using mul_nonneg (show 0 ≤ 1 + speed i by linarith [(hs i).1]) (sq_nonneg (z i))
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa [sub_mul] using mul_nonneg (show 0 ≤ 1 - speed i by linarith [(hs i).2]) (sq_nonneg (z i))

/-- The final scalar Grönwall implication used in Lemma 2.5. Derivatives are only
needed in the open interval; continuity at t=0 supplies its boundary value. -/
theorem nonpos_of_deriv_le {g : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn g (Icc 0 T)) (h0 : g 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt g d t ∧ d ≤ C * g t) :
    ∀ t ∈ Icc 0 T, g t ≤ 0 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * g t
  have he (t : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (-C * y))
      (Real.exp (-C * t) * (-C)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-C)).exp
  have hfd (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ d, HasDerivAt f d t ∧ d ≤ 0 := by
    obtain ⟨d, hd', hle⟩ := hd t ht
    refine ⟨_, (he t).mul hd', ?_⟩
    have hb := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-C * t)).le
    nlinarith
  have hant : AntitoneOn f (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hc)
      (by rw [interior_Icc]; intro t ht; exact (hfd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hfd t ht).choose_spec.1.deriv]; exact (hfd t ht).choose_spec.2)
  intro t ht
  have h := hant (left_mem_Icc.mpr hT) ht ht.1
  change Real.exp (-C * t) * g t ≤ Real.exp (-C * 0) * g 0 at h
  rw [h0, mul_zero] at h
  exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)

/-- Consequence of the integrated balance in the paper. All quantities are
actual functions and spatial integrals; the displayed Leibniz identity is an
explicit hypothesis of this *intermediate* result. -/
theorem zero_on_open_cone_of_balance {e q r : ℝ → ℝ → ℝ} {T X C : ℝ}
    (hT : 0 < T) (hc : ContinuousOn (mass e T X) (Icc 0 T))
    (hinit : ∀ x, e 0 x = 0)
    (hxe : ∀ t ∈ Ico 0 T, ContinuousOn (e t) (Icc (left T X t) (right T X t)))
    (hxr : ∀ t ∈ Ioo 0 T, ContinuousOn (r t) (Icc (left T X t) (right T X t)))
    (hpos : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (left T X t) (right T X t), 0 ≤ e t x)
    (hbound : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (left T X t) (right T X t), r t x ≤ C * e t x)
    (hflux : ∀ t ∈ Ioo 0 T, 0 ≤ e t (right T X t) + q t (right T X t) ∧
      0 ≤ e t (left T X t) - q t (left T X t))
    (hbal : ∀ t ∈ Ioo 0 T, HasDerivAt (mass e T X)
      (-(e t (right T X t) + q t (right T X t)) -
        (e t (left T X t) - q t (left T X t)) +
        ∫ x in left T X t..right T X t, r t x) t) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (left T X t) (right T X t), e t x = 0 := by
  have h0 : mass e T X 0 = 0 := by simp [mass, hinit]
  have hz := nonpos_of_deriv_le (C := C) hT.le hc h0 (by
    intro t ht
    refine ⟨_, hbal t ht, ?_⟩
    have hle := left_le_right ht.2.le X
    have hte : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    have hi := intervalIntegral.integral_mono_on (μ := volume) hle
      ((hxr t ht).intervalIntegrable_of_Icc hle)
      ((continuousOn_const.mul (hxe t hte)).intervalIntegrable_of_Icc hle) (hbound t ht)
    simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hi
    unfold mass
    linarith [(hflux t ht).1, (hflux t ht).2])
  intro t ht x hx
  apply le_antisymm _ (hpos t ht x hx)
  by_contra! hlt
  have hs : left T X t < right T X t := by unfold left right; linarith [ht.2]
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hs (f := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const (hxe t ht)
    (fun y hy ↦ hpos t ht y (Ioc_subset_Icc_self hy)) ⟨x, hx, hlt⟩
  simpa [mass] using (not_lt_of_ge (hz t ⟨ht.1, ht.2.le⟩)) (by simpa [mass] using hp)

end MajdaGradientBlowup.Proofs.ConeEnergy

