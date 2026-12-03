import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the two single-packet tracking errors on a truncated time interval. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace MajdaGradientBlowup.Tracking

def F (t : ℝ) : ℝ := (1-t)⁻¹

theorem F_pos {t : ℝ} (ht : t < 1) : 0 < F t := inv_pos.2 (sub_pos.2 ht)

theorem one_le_F {t : ℝ} (ht : t ∈ Ico 0 1) : 1 ≤ F t := by
  unfold F
  rw [← one_div, le_div_iff₀ (sub_pos.2 ht.2)]
  linarith [ht.1]

theorem F_continuousOn {T : ℝ} (hT : T < 1) : ContinuousOn F (Icc 0 T) :=
  (continuousOn_const.sub continuousOn_id).inv₀ (fun _ ht ↦ (sub_pos.2 (ht.2.trans_lt hT)).ne')

private theorem F_deriv {t : ℝ} (ht : t < 1) : HasDerivAt F ((F t)^2) t := by
  have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).inv (sub_ne_zero.2 ht.ne')
  convert h using 1 <;> first | rfl | (simp [F, inv_pow, one_div])

theorem power_deriv (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun r ↦ (F r)^n) ((n : ℝ) * F t * (F t)^n) t := by
  cases n with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ n =>
    convert (F_deriv ht).pow (n+1) using 1 <;> first | rfl |
      (simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]; ring)

private theorem inverse_weight_deriv (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun r : ℝ ↦ (1-r)^n) (-((n : ℝ) * F t) * (1-t)^n) t := by
  cases n with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ n =>
    convert ((hasDerivAt_id t).const_sub (1 : ℝ)).pow (n+1) using 1 <;> first | rfl |
      (simp only [F, id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ];
       field_simp [(sub_pos.2 ht).ne'])

/-- An upper integral inequality compared to a differentiable supersolution. The integrand
and the tracked quantity need only be continuous on the truncated interval. -/
theorem compare_integral (n : ℕ) {T d : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    {u g W W' : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hW : ContinuousOn W (Icc 0 T))
    (hd : d ≤ W 0) (hmajor : ∀ t ∈ Icc 0 T, u t ≤ d + ∫ s in 0..t, g s)
    (hder : ∀ t ∈ Ioo 0 T, HasDerivAt W (W' t) t)
    (hsuper : ∀ t ∈ Ioo 0 T, g t ≤ W' t + (n : ℝ) * F t * (u t - W t)) :
    ∀ t ∈ Icc 0 T, u t ≤ W t := by
  let G := fun t : ℝ ↦ d + ∫ s in 0..t, g s
  let D := fun t : ℝ ↦ (1-t)^n * (W t - G t)
  have hG : ContinuousOn G (Icc 0 T) := by
    have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT₀ hg
    have hc := intervalIntegral.continuousOn_primitive_interval' hi (show 0 ∈ uIcc 0 T from left_mem_uIcc)
    exact continuousOn_const.add (by simpa only [uIcc_of_le hT₀] using hc)
  have hD : ContinuousOn D (Icc 0 T) :=
    ((continuousOn_const.sub continuousOn_id).pow n).mul (hW.sub hG)
  have dG {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt G (g t) t := by
    have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1.le
      (hg.mono (Icc_subset_Icc_right ht.2.le))
    have hnh := Icc_mem_nhds ht.1 ht.2
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      ⟨Icc 0 T, hnh, hg.aestronglyMeasurable measurableSet_Icc⟩
    exact (intervalIntegral.integral_hasDerivAt_right hi hmeas (hg.continuousAt hnh)).const_add d
  have dd {t : ℝ} (ht : t ∈ Ioo 0 T) : ∃ v : ℝ, HasDerivAt D v t ∧ 0 ≤ v := by
    let a := (n : ℝ) * F t
    let m := (1-t)^n
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (F_pos (ht.2.trans hT)).le
    have hm : 0 ≤ m := pow_nonneg (sub_pos.2 (ht.2.trans hT)).le _
    have hu : u t ≤ G t := hmajor t ⟨ht.1.le, ht.2.le⟩
    have hinner : 0 ≤ W' t - g t - a * (W t - G t) := by
      have hs := hsuper t ht
      change g t ≤ W' t + a * (u t - W t) at hs
      nlinarith only [hs, mul_le_mul_of_nonneg_left hu ha]
    refine ⟨_, (inverse_weight_deriv n (ht.2.trans hT)).mul ((hder t ht).sub (dG ht)), ?_⟩
    change 0 ≤ (-a * m) * (W t - G t) + m * (W' t - g t)
    nlinarith only [mul_nonneg hm hinner]
  have hmono : MonotoneOn D (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hD
    · rw [interior_Icc]
      exact fun t ht ↦ (dd ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ (dd ht).choose_spec.1.deriv.symm ▸ (dd ht).choose_spec.2
  intro t ht
  have hstart : 0 ≤ D 0 := by simpa [D, G] using sub_nonneg.2 hd
  have hprod := hstart.trans (hmono (left_mem_Icc.2 hT₀) ht ht.1)
  have hmpos := pow_pos (sub_pos.2 (ht.2.trans_lt hT)) n
  have hdiff : 0 ≤ W t - G t := nonneg_of_mul_nonneg_right hprod hmpos
  exact (hmajor t ht).trans (sub_nonneg.1 hdiff)

/-- The two characteristic integral inequalities, with the constants of (10). -/
def Input (ε : ℝ) (V E : ℝ → ℝ) (t : ℝ) : Prop :=
  V t ≤ 16*ε + 326400 * (∫ s in 0..t, F s * V s) ∧
  E t ≤ 96*ε + 672 * (∫ s in 0..t, F s * E s) +
    96768 * (∫ s in 0..t, V s * (F s)^2) + 4800*ε * (∫ s in 0..t, (F s)^3)

/-- The error estimates at every time on a strip where the characteristic inequalities hold.
For the second inequality, the explicit comparison function is already a supersolution of
the forced inequality, so the large exponent is not increased by a second Grönwall factor. -/
theorem tracking_bounds {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 ≤ ε)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hInput : ∀ t ∈ Icc 0 T, Input ε V E t) :
    (∀ t ∈ Icc 0 T, V t ≤ 16*ε * (F t)^326400) ∧
    (∀ t ∈ Icc 0 T, E t ≤ 1553184*ε * (F t)^326402) := by
  have hF := F_continuousOn hT
  have hv : ∀ t ∈ Icc 0 T, V t ≤ 16*ε * (F t)^326400 := by
    apply compare_integral 326400 hT₀ hT (d := 16*ε) (W := fun s ↦ 16*ε * (F s)^326400)
      (g := fun s ↦ 326400 * (F s * V s))
      (W' := fun s ↦ (16*ε) * (326400 * F s * (F s)^326400))
      (continuousOn_const.mul (hF.mul hV)) (continuousOn_const.mul (hF.pow 326400))
    · simp only [F, sub_zero, inv_one, one_pow, mul_one, le_refl]
    · intro v hvT
      rw [intervalIntegral.integral_const_mul]
      exact (hInput v hvT).1
    · intro v hvT
      exact (power_deriv 326400 (hvT.2.trans hT)).const_mul _
    · intro v _
      generalize F v ^ 326400 = p
      generalize F v = f
      norm_num only [Nat.cast_ofNat]
      apply le_of_eq
      ring
  exact ⟨hv, fun t ht ↦ by
    let b := fun s ↦ 672 * (F s * E s)
    let g := fun s ↦ 96768 * (V s * (F s)^2)
    let r := fun s ↦ (4800*ε) * (F s)^3
    have hb : ContinuousOn b (Icc 0 T) := continuousOn_const.mul (hF.mul hE)
    have hg : ContinuousOn g (Icc 0 T) := continuousOn_const.mul (hV.mul (hF.pow 2))
    have hr : ContinuousOn r (Icc 0 T) := continuousOn_const.mul (hF.pow 3)
    apply compare_integral 672 hT₀ hT (d := 96*ε) (W := fun s ↦ 1553184*ε * (F s)^326402)
      (g := fun s ↦ b s + g s + r s)
      (W' := fun s ↦ (1553184*ε) * (326402 * F s * (F s)^326402))
      ((hb.add hg).add hr) (continuousOn_const.mul (hF.pow 326402)) _ _ _ _ t ht
    · simp only [F, sub_zero, inv_one, one_pow, mul_one]
      linarith
    · intro v hvT
      have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 v :=
        ContinuousOn.intervalIntegrable_of_Icc hvT.1 (hf.mono (Icc_subset_Icc_right hvT.2))
      rw [intervalIntegral.integral_add (hi (fun s ↦ b s + g s) (hb.add hg)) (hi _ hr),
        intervalIntegral.integral_add (hi _ hb) (hi _ hg)]
      simp only [b, g, r, intervalIntegral.integral_const_mul]
      linarith only [(hInput v hvT).2]
    · intro v hvT
      exact (power_deriv 326402 (hvT.2.trans hT)).const_mul _
    · intro v hvT
      have hf := one_le_F (show v ∈ Ico 0 1 from ⟨hvT.1.le, hvT.2.trans hT⟩)
      have he := hv v ⟨hvT.1.le, hvT.2.le⟩
      let D := (F v)^326402
      have hD : 0 ≤ D := pow_nonneg (F_pos (hvT.2.trans hT)).le _
      have hid : (F v)^326400 * (F v)^2 = D := (pow_add (F v) 326400 2).symm
      have hgB : V v * (F v)^2 ≤ 16*ε*D := by
        calc
          _ ≤ (16*ε * (F v)^326400) * (F v)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
          _ = _ := by rw [mul_assoc, hid]
      have hrB : (F v)^3 ≤ D := pow_le_pow_right₀ hf (by norm_num : 3 ≤ 326402)
      let A := F v
      change 672*(A*E v) + 96768*(V v*A^2) + (4800*ε)*A^3 ≤
        (1553184*ε)*(326402*A*D) + (672 : ℝ)*A*(E v - 1553184*ε*D)
      have hterm := mul_le_mul_of_nonneg_left hgB (by norm_num : (0 : ℝ) ≤ 96768)
      have hterm' := mul_le_mul_of_nonneg_left hrB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4800) hε)
      have hεD := mul_nonneg hε hD
      have hlarge := mul_le_mul_of_nonneg_left hf hεD
      change (ε*D)*1 ≤ (ε*D)*A at hlarge
      change 96768*(V v * A^2) ≤ 96768*(16*ε*D) at hterm
      change (4800*ε)*A^3 ≤ (4800*ε)*D at hterm'
      nlinarith only [hterm, hterm', hεD, hlarge]⟩

/-- The same packet frequency controls every smaller power needed on every truncated strip. -/
theorem threshold_power {S t ε : ℝ} (ht : t ∈ Icc 0 S) (hS : S < 1) (hε : 0 ≤ ε)
    (hf : ε ≤ (1 / 3106368 : ℝ) * (1-S)^326402) {n : ℕ} (hn : n ≤ 326402) :
    ε * (F t)^n ≤ 1 / 3106368 := by
  have hst : F t ≤ F S := inv_anti₀ (sub_pos.2 hS) (by linarith only [ht.2])
  have hpow : (F t)^n ≤ (F S)^326402 := (pow_le_pow_left₀ (F_pos (ht.2.trans_lt hS)).le hst _).trans
    (pow_le_pow_right₀ (one_le_F ⟨ht.1.trans ht.2, hS⟩) hn)
  calc
    _ ≤ ((1 / 3106368 : ℝ) * (1-S)^326402) * (F S)^326402 :=
      mul_le_mul hf hpow (pow_nonneg (F_pos (ht.2.trans_lt hS)).le _) (hε.trans hf)
    _ = 1/3106368 := by
      rw [mul_assoc, ← mul_pow, F, mul_inv_cancel₀ (sub_pos.2 hS).ne', one_pow, mul_one]

/-- Strict improvement, including the two smallness conditions used before applying (10). -/
theorem improved_bounds {S T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, Input ε V E t) :
    ∀ t ∈ Icc 0 T, V t ≤ 3/40 ∧ E t ≤ 1/2 ∧ ε * F t ≤ 1 ∧ 80*ε*(F t)^2 ≤ 1/2 := by
  obtain ⟨hv, he⟩ := tracking_bounds hT₀ (hTS.trans_lt hS) hε hV hE hI
  intro t ht
  have hs : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans hTS⟩
  have ha := threshold_power hs hS hε hf (show 326400 ≤ 326402 by decide)
  have hN := threshold_power hs hS hε hf (show 326402 ≤ 326402 by decide)
  have h₁ := threshold_power hs hS hε hf (show 1 ≤ 326402 by decide)
  have h₂ := threshold_power hs hS hε hf (show 2 ≤ 326402 by decide)
  rw [pow_one] at h₁
  refine ⟨(hv _ ht).trans ?_, (he _ ht).trans ?_, h₁.trans (by norm_num), ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 16)).trans (by norm_num)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 1553184)).trans (by norm_num)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 80)).trans (by norm_num)

/-- If (10) is available at each endpoint whose strict bootstrap hypotheses hold at all
earlier times, there is no first exit on the truncated interval. -/
theorem no_first_exit {S T ε : ℝ} {V E : ℝ → ℝ} (_hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hderive : ∀ r ∈ Icc 0 T, (∀ s ∈ Ico 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r) :
    ∀ t ∈ Icc 0 T, V t < 3/20 ∧ E t < 1 := by
  let bad := (Icc 0 T ∩ V ⁻¹' Ici (3/20)) ∪ (Icc 0 T ∩ E ⁻¹' Ici 1)
  have hbclosed : IsClosed bad := (hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
    (hE.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hbsub : bad ⊆ Icc 0 T := union_subset inter_subset_left inter_subset_left
  have hc : IsCompact bad := isCompact_Icc.of_isClosed_subset hbclosed hbsub
  intro t ht
  by_contra hexit
  have hbad (r : ℝ) (hr : r ∈ Icc 0 T) (h : ¬ (V r < 3/20 ∧ E r < 1)) : r ∈ bad := by
    by_cases hv : V r < 3/20
    · exact Or.inr ⟨hr, le_of_not_gt (fun he ↦ h ⟨hv, he⟩)⟩
    · exact Or.inl ⟨hr, le_of_not_gt hv⟩
  have htbad : t ∈ bad := hbad t ht hexit
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn (f := id) ⟨t, htbad⟩ continuousOn_id
  have haT := hbsub ha
  have before : ∀ s ∈ Ico 0 a, V s < 3/20 ∧ E s < 1 := by
    intro s hs
    by_contra h
    have hsbad := hbad s ⟨hs.1, hs.2.le.trans haT.2⟩ h
    exact hs.2.not_ge (hmin hsbad)
  have hI : ∀ r ∈ Icc 0 a, Input ε V E r := fun r hr ↦
    hderive r ⟨hr.1, hr.2.trans haT.2⟩ (fun s hs ↦ before s ⟨hs.1, hs.2.trans_le hr.2⟩)
  have hs := improved_bounds haT.1 (haT.2.trans hTS) hS hε hf
    (hV.mono (Icc_subset_Icc_right haT.2)) (hE.mono (Icc_subset_Icc_right haT.2))
    hI a ⟨haT.1, le_rfl⟩
  rcases ha with ha | ha
  · have hbadV : 3/20 ≤ V a := ha.2
    linarith only [hs.1, hbadV]
  · have hbadE : 1 ≤ E a := ha.2
    linarith only [hs.2.1, hbadE]

/-- Closedness of the set of endpoints satisfying both integral inequalities makes it possible
to derive them only while the bootstrap bounds are strict, and then pass to a first exit. -/
private theorem input_closed {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T)) :
    IsClosed {t | t ∈ Icc 0 T ∧ Input ε V E t} := by
  have prim (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (Icc 0 T) := by
    have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT₀ hc
    simpa only [uIcc_of_le hT₀] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hF := F_continuousOn hT
  let vR := fun t ↦ 16*ε + 326400 * (∫ s in 0..t, F s * V s)
  let eR := fun t ↦ 96*ε + 672 * (∫ s in 0..t, F s * E s) +
    96768 * (∫ s in 0..t, V s * (F s)^2) + 4800*ε * (∫ s in 0..t, (F s)^3)
  have hvR : ContinuousOn vR (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (prim _ (hF.mul hV)))
  have heR : ContinuousOn eR (Icc 0 T) :=
    ((continuousOn_const.add (continuousOn_const.mul (prim _ (hF.mul hE)))).add
      (continuousOn_const.mul (prim _ (hV.mul (hF.pow 2))))).add
      (continuousOn_const.mul (prim _ (hF.pow 3)))
  have hvC := (hV.sub hvR).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  have heC := (hE.sub heR).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  convert hvC.inter heC using 1
  ext t
  change (t ∈ Icc 0 T ∧ V t ≤ vR t ∧ E t ≤ eR t) ↔
    (t ∈ Icc 0 T ∧ V t - vR t ≤ 0) ∧ (t ∈ Icc 0 T ∧ E t - eR t ≤ 0)
  simp only [sub_nonpos]
  tauto

/-- Endpoint-safe bootstrap: the characteristic inequalities are assumed only on strictly
admissible closed strips. All the quantitative conclusions then hold on the whole strip. -/
theorem closed_bootstrap {S T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hinit : V 0 < 3/20 ∧ E 0 < 1)
    (hderive : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r) :
    ∀ t ∈ Icc 0 T, V t ≤ 16*ε*(F t)^326400 ∧ E t ≤ 1553184*ε*(F t)^326402 ∧
      V t ≤ 3/40 ∧ E t ≤ 1/2 ∧ ε * F t ≤ 1 ∧ 80*ε*(F t)^2 ≤ 1/2 := by
  have hc := input_closed (ε := ε) hT₀ (hTS.trans_lt hS) hV hE
  have hext : ∀ r ∈ Icc 0 T, (∀ s ∈ Ico 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r := by
    intro r hr hprefix
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact hderive 0 hr (fun s hs ↦ (le_antisymm hs.2 hs.1) ▸ hinit)
    · have hinc : Ico 0 r ⊆ {t | t ∈ Icc 0 T ∧ Input ε V E t} := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hr.2⟩
        exact ⟨hsT, hderive s hsT (fun v hv ↦ hprefix v ⟨hv.1, hv.2.trans_lt hs.2⟩)⟩
      have hend : r ∈ closure (Ico 0 r) := by
        rw [closure_Ico h.ne]
        exact right_mem_Icc.2 h.le
      exact (closure_minimal hinc hc hend).2
  have hstrict := no_first_exit hT₀ hTS hS hε hf hV hE hext
  have hI : ∀ r ∈ Icc 0 T, Input ε V E r := fun r hr ↦
    hderive r hr (fun s hs ↦ hstrict s ⟨hs.1, hs.2.trans hr.2⟩)
  have htrack := tracking_bounds hT₀ (hTS.trans_lt hS) hε hV hE hI
  exact fun t ht ↦ ⟨htrack.1 t ht, htrack.2 t ht, improved_bounds hT₀ hTS hS hε hf hV hE hI t ht⟩

end MajdaGradientBlowup.Tracking
