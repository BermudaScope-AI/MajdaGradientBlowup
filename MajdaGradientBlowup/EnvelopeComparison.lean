import MajdaGradientBlowup.Tracking

open Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

namespace MajdaGradientBlowup.Envelope

/-- Scalar comparison on the complete spatial envelope, with its actual initial bound 16. -/
theorem riccati_compare {T : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    {M : ℝ → ℝ} (hc : ContinuousOn M (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ M t)
    (hineq : ∀ t ∈ Icc 0 T, M t ≤ 16 + ∫ s in 0..t, M s ^ 2 / 16) :
    ∀ t ∈ Icc 0 T, M t ≤ 16*Tracking.F t := by
  let Z := fun t : ℝ ↦ 16 + ∫ s in 0..t, M s^2/16
  have hg : ContinuousOn (fun s ↦ M s^2/16) (Icc 0 T) := (hc.pow 2).div_const _
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT₀ hg
  have hprimitive := intervalIntegral.continuousOn_primitive_interval' hi
    (show 0 ∈ uIcc 0 T from left_mem_uIcc)
  have hZ : ContinuousOn Z (Icc 0 T) :=
    continuousOn_const.add (by simpa only [uIcc_of_le hT₀] using hprimitive)
  have hzp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Z t := by
    have hz : 0 ≤ ∫ s in 0..t, M s^2/16 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ by positivity)
    dsimp [Z]
    linarith
  have hd {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt Z (M t^2/16) t := by
    have hn' := Icc_mem_nhds ht.1 ht.2
    have hm : StronglyMeasurableAtFilter (fun s ↦ M s^2/16) (𝓝 t) volume :=
      ⟨Icc 0 T, hn', hg.aestronglyMeasurable measurableSet_Icc⟩
    exact (intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1.le
        (hg.mono (Icc_subset_Icc_right ht.2.le))) hm (hg.continuousAt hn')).const_add 16
  let Q := fun t : ℝ ↦ (Z t)⁻¹ + t/16
  have hQ : ContinuousOn Q (Icc 0 T) :=
    (hZ.inv₀ (fun t ht ↦ (hzp t ht).ne')).add (continuousOn_id.div_const _)
  have dQ {t : ℝ} (ht : t ∈ Ioo 0 T) : ∃ d, HasDerivAt Q d t ∧ 0 ≤ d := by
    have hz := hzp t ⟨ht.1.le,ht.2.le⟩
    have ht' := ((hd ht).inv hz.ne').add ((hasDerivAt_id t).div_const 16)
    refine ⟨_, ht', ?_⟩
    have hsq := mul_self_le_mul_self (hn t ⟨ht.1.le,ht.2.le⟩) (hineq t ⟨ht.1.le,ht.2.le⟩)
    change M t * M t ≤ Z t * Z t at hsq
    field_simp [hz.ne']
    nlinarith
  have hm : MonotoneOn Q (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hQ
    · rw [interior_Icc]
      intro t ht
      exact (dQ ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(dQ ht).choose_spec.1.deriv]
      exact (dQ ht).choose_spec.2
  intro t ht
  have H := hm (left_mem_Icc.mpr hT₀) ht ht.1
  have hz := hzp t ht
  have ht1 := ht.2.trans_lt hT
  have h0 : Z 0 = 16 := by simp [Z]
  change (Z 0)⁻¹ + 0/16 ≤ (Z t)⁻¹+t/16 at H
  rw [h0] at H
  have hbound : Z t * (1-t) ≤ 16 := by
    have hh := mul_le_mul_of_nonneg_right H hz.le
    field_simp [hz.ne'] at hh
    linarith
  apply (hineq t ht).trans
  change Z t ≤ 16*(1-t)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht1)]
  exact hbound

end MajdaGradientBlowup.Envelope
