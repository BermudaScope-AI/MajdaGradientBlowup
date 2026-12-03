import MajdaGradientBlowup.Scales
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-! Regularity of the explicit initial datum, and oscillation of its third derivative component. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace MajdaGradientBlowup.Datum

theorem bump_eq (x : ℝ) : bump x = expNegInvGlue x := by
  by_cases h : 0 < x
  · simp [bump, expNegInvGlue, h, h.not_ge]
  · simp [bump, expNegInvGlue, h, le_of_not_gt h]

theorem cutoff_transition (x : ℝ) : cutoff x = Real.smoothTransition ((3 - |x|) / 2) := by
  simp only [cutoff, Real.smoothTransition, bump_eq]

theorem cutoff_plateau {x : ℝ} (hx : |x| ≤ 1) : cutoff x = 1 := by
  exact (cutoff_transition x).trans (Real.smoothTransition.one_of_one_le (by linarith))

theorem cutoff_vanishes {x : ℝ} (hx : 3 ≤ |x|) : cutoff x = 0 := by
  exact (cutoff_transition x).trans (Real.smoothTransition.zero_of_nonpos (by linarith))

private theorem cutoff_product : cutoff = fun x ↦ Real.smoothTransition ((3 - x) / 2) *
    Real.smoothTransition ((3 + x) / 2) := by
  funext x
  rw [cutoff_transition]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, Real.smoothTransition.one_of_one_le (x := (3 + x) / 2) (by linarith),
      mul_one]
  · rw [abs_of_nonpos h, Real.smoothTransition.one_of_one_le (x := (3 - x) / 2) (by linarith),
      one_mul, sub_neg_eq_add]

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  rw [cutoff_product]
  fun_prop

private theorem smoothP : ContDiff ℝ ∞ P := by
  unfold P
  exact Real.contDiff_cosh.log (fun x ↦ (Real.cosh_pos x).ne')

theorem packetDatum_smooth (ε : ℝ) : ContDiff ℝ ∞ (packetDatum ε) := by
  apply contDiff_pi.2
  intro i
  have hχ := cutoff_smooth
  have hP := smoothP
  fin_cases i <;> simp [packetDatum] <;> fun_prop

def term (k : ℕ) (x : ℝ) := packetDatum (freqParam k) (scale k * (x - center k))

theorem term_smooth (k : ℕ) : ContDiff ℝ ∞ (term k) := by
  exact (packetDatum_smooth _).comp (by fun_prop)

theorem outside_term_zero {x : ℝ} {k : ℕ} (hx : x ∉ Scales.packetBand (k + 1)) :
    term k x = 0 := by
  have hz : 3 ≤ |scale k * (x - center k)| := by
    by_contra! h
    apply hx
    apply Scales.scaled_support_radius (by omega) (t := 0) (by norm_num)
    simpa [Scales.scale_succ_eq, center] using h.le
  ext i
  fin_cases i <;> simp [term, packetDatum, cutoff_vanishes hz, P]

/-- On its own band, the locally finite sum has exactly the value of the corresponding term. -/
theorem datum_eq_term {k : ℕ} {x : ℝ} (hx : x ∈ Scales.packetBand (k + 1)) :
    datum x = term k x := by
  unfold datum
  apply tsum_eq_single k
  intro j hj
  apply outside_term_zero
  exact fun hjx ↦ (Set.disjoint_left.1 (Scales.packetBand_disjoint (by omega :
    k + 1 ≠ j + 1))) hx hjx

theorem smooth_datum : ContDiff ℝ ∞ datum := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨O, hOx, hfin⟩ := Scales.actual_bands_locallyFinite x
  let I := hfin.toFinset
  have hloc : datum =ᶠ[𝓝 x] (fun y ↦ ∑ k ∈ I, term k y) := by
    filter_upwards [hOx] with y hy
    unfold datum
    apply tsum_eq_sum
    intro k hk
    apply outside_term_zero
    intro hband
    apply hk
    apply hfin.mem_toFinset.mpr
    exact ⟨y, by simpa only [Scales.packetBand_succ_eq] using hband, hy⟩
  exact (ContDiffAt.congr_of_eventuallyEq (f := fun y ↦ ∑ k ∈ I, term k y)
    (ContDiff.sum (fun k _ ↦ term_smooth k)).contDiffAt hloc)

theorem actual_scale_pos (k : ℕ) : 0 < scale k :=
  Scales.scale_succ_eq k ▸ Scales.scale_pos (show 1 ≤ k + 1 by omega)

theorem actual_scale_lt_one (k : ℕ) : scale k < 1 :=
  Scales.scale_succ_eq k ▸ Scales.scale_lt_one (k + 1)

theorem actual_scale_half (k : ℕ) : 1 / 2 ≤ scale k := by
  rw [← Scales.scale_succ_eq]
  exact Scales.half_le_scale (by omega)

private theorem in_band {k : ℕ} {x : ℝ} (hx : |scale k * (x - center k)| < 1) :
    x ∈ Scales.packetBand (k + 1) := by
  apply Scales.scaled_support_radius (by omega) (t := 0) (by norm_num)
  simp only [Scales.scale_succ_eq, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  change |scale k * (x - center k)| ≤ 3
  linarith

/-- Third component of the derivative at every interior point of the flat part of the cutoff. -/
theorem deriv_datum_third {k : ℕ} {x : ℝ} (hx : |scale k * (x - center k)| < 1) :
    deriv datum x 2 = -32 * scale k * Real.cos (scale k * (x - center k) / freqParam k) := by
  have hnear : ∀ᶠ y in 𝓝 x, |scale k * (y - center k)| < 1 :=
    (Continuous.continuousAt (by fun_prop : Continuous (fun y : ℝ ↦
      |scale k * (y - center k)|))).eventually_lt continuousAt_const hx
  have heq : (fun y ↦ datum y 2) =ᶠ[𝓝 x]
      (fun y ↦ (-32 * freqParam k) * Real.sin (scale k * (y - center k) / freqParam k)) := by
    filter_upwards [hnear] with y hy
    rw [datum_eq_term (in_band hy)]
    simp [term, packetDatum, cutoff_plateau hy.le]
    ring
  have hs : HasDerivAt (fun y : ℝ ↦ scale k * (y - center k) / freqParam k)
      (scale k / freqParam k) x := by
    simpa using (((hasDerivAt_id x).sub_const (center k)).const_mul (scale k)).div_const (freqParam k)
  have hsin := (hs.sin.const_mul (-32 * freqParam k)).congr_of_eventuallyEq heq
  have hd := hasDerivAt_pi.1 ((smooth_datum.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := x)) (2 : Fin 3)
  rw [← hd.deriv, hsin.deriv]
  field_simp [(Scales.actual_frequency k).1.ne']

theorem scale_limit : Tendsto scale atTop (𝓝 1) := by
  have h : Tendsto Scales.scale atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  simpa only [Function.comp_def, Scales.scale_succ_eq] using h.comp (tendsto_add_atTop_nat 1)

theorem freq_limit : Tendsto freqParam atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub scale_limit).pow 326402
  have h' := (tendsto_const_nhds (x := (1 / 3106368 : ℝ))).mul h
  simpa only [← (Scales.actual_frequency _).2, sub_self, zero_pow (by decide : 326402 ≠ 0),
    mul_zero] using h'

/-- The displacement from the center to the opposite phase of the third component. -/
def shift (k : ℕ) : ℝ := Real.pi * freqParam k / scale k

theorem shift_pos (k : ℕ) : 0 < shift k :=
  div_pos (mul_pos Real.pi_pos (Scales.actual_frequency k).1) (actual_scale_pos k)

theorem shift_limit : Tendsto shift atTop (𝓝 0) := by
  change Tendsto (fun k ↦ Real.pi * freqParam k / scale k) atTop (𝓝 0)
  simpa only [Pi.div_def, mul_zero, zero_div] using
    ((tendsto_const_nhds (x := Real.pi)).mul freq_limit).div scale_limit
      (by norm_num : (1 : ℝ) ≠ 0)

theorem not_uniform_deriv : ¬UniformContinuous (deriv datum) := by
  intro hu
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.1
    (uniformContinuous_pi.1 hu (2 : Fin 3)) 1 (by norm_num)
  obtain ⟨k, hkδ, hk₁⟩ := ((shift_limit.eventually (gt_mem_nhds hδ)).and
    (shift_limit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  have hp := shift_pos k
  have hs := actual_scale_pos k
  have harg : scale k * ((center k + shift k) - center k) = Real.pi * freqParam k := by
    unfold shift
    field_simp [hs.ne']
    ring
  have hflat : |scale k * ((center k + shift k) - center k)| < 1 := by
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hs, abs_of_pos hp]
    exact (mul_lt_mul_of_pos_right (actual_scale_lt_one k) hp).trans_le (by simpa using hk₁.le)
  have hfirst : deriv datum (center k) 2 = -32 * scale k := by
    simpa using deriv_datum_third (x := center k) (k := k) (by simp)
  have hsecond : deriv datum (center k + shift k) 2 = 32 * scale k := by
    rw [deriv_datum_third hflat, harg]
    simp [(Scales.actual_frequency k).1.ne']
  have hsδ : dist (center k) (center k + shift k) < δ := by
    simpa [Real.dist_eq, abs_of_pos hp] using hkδ
  have hsmall := hdist hsδ
  change dist (deriv datum (center k) 2) (deriv datum (center k + shift k) 2) < 1 at hsmall
  rw [hfirst, hsecond, Real.dist_eq, abs_of_neg (by linarith : -32 * scale k - 32 * scale k < 0)]
    at hsmall
  linarith [actual_scale_half k]

/-- Near any point all but at most one term vanish identically, also at band edges. -/
theorem locally_a_term (x : ℝ) : ∃ k, datum =ᶠ[𝓝 x] term k := by
  classical
  have hloc : LocallyFinite (fun k ↦ Scales.packetBand (k + 1)) := by
    simpa only [Scales.packetBand_succ_eq] using Scales.actual_bands_locallyFinite
  have hnear := hloc.eventually_subset (fun _ ↦ isClosed_Icc) x
  have hk : ∃ k, ∀ j, j ≠ k → x ∉ Scales.packetBand (j + 1) := by
    by_cases h : ∃ k, x ∈ Scales.packetBand (k + 1)
    · obtain ⟨k, hx⟩ := h
      exact ⟨k, fun j hj hy ↦ (Set.disjoint_left.1 (Scales.packetBand_disjoint (by omega :
        k + 1 ≠ j + 1))) hx hy⟩
    · exact ⟨0, fun j _ hj ↦ h ⟨j, hj⟩⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  filter_upwards [hnear] with y hy
  unfold datum
  apply tsum_eq_single k
  exact fun j hj ↦ outside_term_zero (fun h ↦ hk j hj (hy h))

theorem cutoff_bounds (x : ℝ) : 0 ≤ cutoff x ∧ cutoff x ≤ 1 := by
  rw [cutoff_transition]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_derivative_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv cutoff x| ≤ C := by
  have hc : Continuous (fun x ↦ |deriv cutoff x|) :=
    (cutoff_smooth.continuous_deriv (by simp)).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).bddAbove_image hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases h : x ∈ Icc (-3 : ℝ) 3
  · exact (hC (mem_image_of_mem _ h)).trans (le_max_left _ _)
  · have hx : 3 < |x| := by
      by_contra! h'
      exact h (abs_le.1 h')
    have he : cutoff =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hx] with y hy
      exact cutoff_vanishes hy.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

theorem freq_le_one (k : ℕ) : freqParam k ≤ 1 := by
  have h : 1 - scale k ≤ 1 := by linarith [actual_scale_pos k]
  have h' : 0 ≤ 1 - scale k := by linarith [actual_scale_lt_one k]
  rw [(Scales.actual_frequency k).2]
  have hp : (1 - scale k)^326402 ≤ 1 := pow_le_one₀ h' h
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 3106368)).trans (by norm_num)

private def wave (k : ℕ) (m x : ℝ) : ℝ :=
  16 * freqParam k * cutoff (scale k * (x - center k)) *
    Real.sin (m * (scale k * (x - center k)) / freqParam k)

private theorem wave_bound (k : ℕ) (m x : ℝ) : |wave k m x| ≤ 16 := by
  let z := scale k * (x - center k)
  have h₁ := (cutoff_bounds z).1
  have h₂ := (cutoff_bounds z).2
  have hε := (Scales.actual_frequency k).1
  change |16 * freqParam k * cutoff z * Real.sin _| ≤ 16
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * freqParam k * cutoff z)]
  calc
    _ ≤ 16 * freqParam k * cutoff z := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    _ ≤ 16 * freqParam k := mul_le_of_le_one_right (by positivity) h₂
    _ ≤ 16 := by linarith [freq_le_one k]

private theorem wave_deriv (k : ℕ) (m x : ℝ) :
    let z := scale k * (x - center k)
    let θ := m * z / freqParam k
    HasDerivAt (wave k m)
      (16 * scale k * (freqParam k * deriv cutoff z * Real.sin θ + m * cutoff z * Real.cos θ))
      x := by
  dsimp only
  have hz : HasDerivAt (fun y ↦ scale k * (y - center k)) (scale k) x := by
    simpa using ((hasDerivAt_id x).sub_const (center k)).const_mul (scale k)
  have hχ := ((cutoff_smooth.differentiable (by simp) _).hasDerivAt).comp x hz
  have h := (hχ.const_mul (16 * freqParam k)).mul (((hz.const_mul m).div_const (freqParam k)).sin)
  convert h using 1 <;> first | rfl |
    (simp only [Function.comp_apply]; field_simp [(Scales.actual_frequency k).1.ne'])

private theorem wave_deriv_bound {C m : ℝ} (hC : 0 ≤ C) (hχ : ∀ z, |deriv cutoff z| ≤ C)
    (hm : |m| ≤ 2) (k : ℕ) (x : ℝ) : |deriv (wave k m) x| ≤ 16 * (C + 2) := by
  let z := scale k * (x - center k)
  let θ := m * z / freqParam k
  have hA : |freqParam k * deriv cutoff z * Real.sin θ| ≤ C := by
    rw [abs_mul, abs_mul, abs_of_pos (Scales.actual_frequency k).1]
    calc
      _ ≤ (1 * C) * 1 := mul_le_mul (mul_le_mul (freq_le_one k) (hχ z) (abs_nonneg _) zero_le_one)
        (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
      _ = C := by ring
  have hB : |m * cutoff z * Real.cos θ| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_bounds z).1]
    calc
      _ ≤ (2 * 1 : ℝ) * 1 := mul_le_mul (mul_le_mul hm (cutoff_bounds z).2
        (cutoff_bounds z).1 (by norm_num)) (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  rw [(wave_deriv k m x).deriv, abs_mul, abs_of_pos (mul_pos (by norm_num) (actual_scale_pos k))]
  calc
    _ ≤ (16 * 1) * (C + 2) := mul_le_mul (by linarith [actual_scale_lt_one k])
      ((abs_add_le _ _).trans (add_le_add hA hB)) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

private def assemble (z : ℝ × ℝ) : V :=
  let y := -(2*z.1 + z.2)/4
  ![2 * P y, y, -(2 * z.1)]

private theorem assemble_smooth : ContDiff ℝ ∞ assemble := by
  apply contDiff_pi.2
  intro i
  have hP := smoothP
  fin_cases i <;> simp [assemble] <;> fun_prop

private theorem term_as_assemble (k : ℕ) :
    term k = fun x ↦ assemble (wave k 1 x, wave k 2 x) := by
  ext x i
  fin_cases i <;> simp [term, packetDatum, assemble, wave]

/-- Both the state and the first derivative are bounded for the single fixed initial datum. -/
theorem dataClass_datum : DataClass datum := by
  obtain ⟨C, hC, hχ⟩ := cutoff_derivative_bounded
  let K : Set (ℝ × ℝ) := Icc (-16 : ℝ) 16 ×ˢ Icc (-16 : ℝ) 16
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, hA⟩ := hK.bddAbove_image assemble_smooth.continuous.norm.continuousOn
  obtain ⟨L, hL⟩ :=
    hK.bddAbove_image (assemble_smooth.continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨smooth_datum.of_le (by simp), A + max L 0 * (16 * (C + 2)), fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := locally_a_term x
  rw [hk.eq_of_nhds, hk.deriv_eq, term_as_assemble]
  let z := (wave k 1 x, wave k 2 x)
  let w := (deriv (wave k 1) x, deriv (wave k 2) x)
  have hz : z ∈ K := ⟨abs_le.mp (wave_bound _ _ _), abs_le.mp (wave_bound _ _ _)⟩
  have hdz : HasDerivAt (fun y ↦ (wave k 1 y, wave k 2 y)) w x :=
    (wave_deriv k 1 x).differentiableAt.hasDerivAt.prodMk
      (wave_deriv k 2 x).differentiableAt.hasDerivAt
  have hab := (assemble_smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt x hdz
  change ‖assemble z‖ + ‖deriv (assemble ∘ (fun y ↦ (wave k 1 y, wave k 2 y))) x‖ ≤ _
  rw [hab.deriv]
  apply add_le_add (hA (mem_image_of_mem _ hz))
  apply ((fderiv ℝ assemble z).le_opNorm w).trans
  apply mul_le_mul ((hL (mem_image_of_mem _ hz)).trans (le_max_left _ _)) _ (norm_nonneg _)
    (le_max_right _ _)
  exact norm_prod_le_iff.2 ⟨wave_deriv_bound hC hχ (by norm_num : |(1 : ℝ)| ≤ 2) k x,
    wave_deriv_bound hC hχ (by norm_num : |(2 : ℝ)| ≤ 2) k x⟩

private theorem glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

private theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  by_cases h : x ≤ 0
  · simp [expNegInvGlue, h]
  · simp [expNegInvGlue, h, (lt_of_not_ge h).le]

private theorem glue_deriv_bound (x : ℝ) : |deriv expNegInvGlue x| ≤ 2 := by
  rw [(glue_deriv x).deriv, abs_of_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))]
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · have h := Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.2 (lt_of_not_ge hx).le) 2
    norm_num at h
    rw [expNegInvGlue, if_neg hx, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    rw [inv_pow]
    linarith

private theorem glue_denominator_bound (x : ℝ) :
    (1 : ℝ) / 9 ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  have he₂ : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, sq_nonneg (3 - Real.exp 1),
      mul_nonneg (show 0 ≤ 3 - Real.exp 1 by linarith [Real.exp_one_lt_three])
        (show 0 ≤ 3 + Real.exp 1 by positivity)]
  have hb : (1 : ℝ) / 9 ≤ expNegInvGlue (1 / 2) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos _) he₂
    norm_num [expNegInvGlue, Real.exp_neg, one_div] at hh ⊢
    exact hh
  rcases le_or_gt (1 / 2 : ℝ) x with h | h
  · exact (hb.trans (expNegInvGlue.monotone h)).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (hb.trans (expNegInvGlue.monotone (by linarith : 1 / 2 ≤ 1 - x))).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private theorem transition_deriv_bound (x : ℝ) : |deriv Real.smoothTransition x| ≤ 324 := by
  let b := expNegInvGlue x
  let d := expNegInvGlue (1 - x)
  let p := deriv expNegInvGlue x
  let q := deriv expNegInvGlue (1 - x)
  have h₁ : HasDerivAt expNegInvGlue p x := (glue_deriv x).differentiableAt.hasDerivAt
  have hw : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have h₂ : HasDerivAt (fun y ↦ expNegInvGlue (1 - y)) (-q) x := by
    simpa [Function.comp_def, q] using (glue_deriv (1-x)).differentiableAt.hasDerivAt.comp x hw
  have hdpos : 0 < b + d := Real.smoothTransition.pos_denom _
  have hd : HasDerivAt Real.smoothTransition ((p * d + b * q) / (b + d)^2) x := by
    convert h₁.div (h₁.add h₂) hdpos.ne' using 1 <;> first | rfl |
      (change (p*d + b*q) / (b+d)^2 = (p*(b+d) - b*(p + -q)) / (b+d)^2; congr 1; ring)
  have hn : |p * d + b * q| ≤ 4 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg x),
      abs_of_nonneg (expNegInvGlue.nonneg (1-x))]
    have hp := mul_le_mul (glue_deriv_bound x) (glue_le_one (1-x))
      (expNegInvGlue.nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hq := mul_le_mul (glue_le_one x) (glue_deriv_bound (1-x))
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact (add_le_add hp hq).trans (by norm_num)
  rw [hd.deriv, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hdpos)]
  have hl : 1 / 9 ≤ b + d := glue_denominator_bound x
  have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 9) hl
  nlinarith

private theorem cutoff_numerical_bound (x : ℝ) : |deriv cutoff x| ≤ 324 := by
  let a := (3 - x) / 2
  let b := (3 + x) / 2
  have ha : HasDerivAt (fun y : ℝ ↦ (3 - y) / 2) (-1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_sub (3 : ℝ)).div_const 2
  have hb : HasDerivAt (fun y : ℝ ↦ (3 + y) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add (3 : ℝ)).div_const 2
  have ht (v : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition v) v :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) v).hasDerivAt
  rw [cutoff_product]
  have hd := ((ht a).comp x ha).mul ((ht b).comp x hb)
  simp only [Pi.mul_def, Function.comp_def] at hd
  rw [hd.deriv]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have hA : |Real.smoothTransition a| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hB : |Real.smoothTransition b| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have ha' : |deriv Real.smoothTransition a| * |(-1 / 2 : ℝ)| ≤ 162 := by
    norm_num
    linarith [transition_deriv_bound a]
  have hb' : |deriv Real.smoothTransition b| * |(1 / 2 : ℝ)| ≤ 162 := by
    norm_num
    linarith [transition_deriv_bound b]
  exact (add_le_add (mul_le_mul ha' hB (abs_nonneg _) (by norm_num))
    (mul_le_mul hA hb' (by positivity) (by norm_num))).trans (by norm_num)

private theorem tapered_wave_bound (k : ℕ) (m x : ℝ) :
    |deriv (wave k m) x| ≤ 16 * (1 + |m|) := by
  let z := scale k * (x - center k)
  let θ := m * z / freqParam k
  have hε : freqParam k ≤ 1/3106368 := by
    rw [(Scales.actual_frequency k).2]
    have hp : (1 - scale k)^326402 ≤ 1 :=
      pow_le_one₀ (by linarith [actual_scale_lt_one k]) (by linarith [actual_scale_pos k])
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 3106368)
  have hA : |freqParam k * deriv cutoff z * Real.sin θ| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (Scales.actual_frequency k).1]
    calc
      _ ≤ (1 / 3106368 * 324 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul hε (cutoff_numerical_bound _) (abs_nonneg _) (by norm_num))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hB : |m * cutoff z * Real.cos θ| ≤ |m| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_bounds z).1]
    calc
      _ ≤ (|m| * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_bounds z).2 (abs_nonneg _))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [(wave_deriv k m x).deriv, abs_mul, abs_of_pos (mul_pos (by norm_num) (actual_scale_pos k))]
  exact mul_le_mul (by linarith [actual_scale_lt_one k]) ((abs_add_le _ _).trans (add_le_add hA hB))
    (abs_nonneg _) (by norm_num)

/-- The numerical 64 in the initial derivative field of the main witness. -/
theorem datum_gradient (x : ℝ) : ‖deriv datum x‖ ≤ 64 := by
  obtain ⟨k, hk⟩ := locally_a_term x
  let a := wave k 1
  let b := wave k 2
  let y := fun r ↦ -(2 * a r + b r) / 4
  let da := deriv a x
  let db := deriv b x
  let dy := -(2 * da + db) / 4
  have ha : HasDerivAt a da x := (wave_deriv k 1 x).differentiableAt.hasDerivAt
  have hb : HasDerivAt b db x := (wave_deriv k 2 x).differentiableAt.hasDerivAt
  have hy : HasDerivAt y dy x := (((ha.const_mul 2).add hb).neg.div_const 4)
  have hP : HasDerivAt P (Real.tanh (y x)) (y x) := by
    unfold P
    simpa only [Real.tanh_eq_sinh_div_cosh] using
      (Real.hasDerivAt_cosh (y x)).log (Real.cosh_pos _).ne'
  let D : V := ![2 * (Real.tanh (y x) * dy), dy, -(2 * da)]
  have hg : HasDerivAt (term k) D x := by
    rw [term_as_assemble]
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact ((hP.comp x hy).const_mul 2)
    · exact hy
    · exact (ha.const_mul 2).neg
  rw [hk.deriv_eq, hg.deriv]
  have ha' : |da| ≤ 32 := by
    have h := tapered_wave_bound k 1 x
    norm_num at h
    exact h
  have hb' : |db| ≤ 48 := by
    have h := tapered_wave_bound k 2 x
    norm_num at h
    exact h
  have hy' : |dy| ≤ 28 := by
    change |-(2 * da + db) / 4| ≤ 28
    rw [abs_div, abs_neg]
    norm_num
    have hi := abs_add_le (2 * da) db
    rw [abs_mul] at hi
    norm_num at hi
    linarith
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)).2
  intro i
  fin_cases i
  · change |2 * (Real.tanh (y x) * dy)| ≤ 64
    rw [abs_mul, abs_mul]
    norm_num
    have hbnd := mul_le_mul (Real.abs_tanh_lt_one (y x)).le hy' (abs_nonneg _) zero_le_one
    linarith
  · change |dy| ≤ 64
    linarith
  · change |-(2 * da)| ≤ 64
    rw [abs_neg, abs_mul]
    norm_num
    linarith

end MajdaGradientBlowup.Datum
