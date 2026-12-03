import MajdaGradientBlowup.Tracking
import MajdaGradientBlowup.Residual
import MajdaGradientBlowup.Compatibility
import MajdaGradientBlowup.CoefficientBounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Integrating the three characteristic derivatives before taking the spatial supremum. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval BoundedContinuousFunction

namespace MajdaGradientBlowup.CharacteristicEstimates

abbrev Profiles := ℝ → (ℝ →ᵇ V)

/-- A supremum over space and the components at a single time. -/
def size (v : Profiles) (t : ℝ) := ‖v t‖

theorem size_continuousOn {v : Profiles} {I : Set ℝ} (h : ContinuousOn v I) :
    ContinuousOn (size v) I := h.norm

theorem component_le_size (v : Profiles) (s x : ℝ) (i : Fin 3) : |v s x i| ≤ size v s :=
  (norm_le_pi_norm (v s x) i).trans ((v s).norm_coe_le_norm x)

def trace (v : Field 3) (i : Fin 3) (x₀ s : ℝ) := v s (x₀ + speeds i*s) i

private theorem integral_comparison {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ a, HasDerivAt f a s ∧ a ≤ g s) :
    f T ≤ f 0 + ∫ s in 0..T, g s := by
  let G := fun s : ℝ ↦ ∫ w in 0..s, g w
  have hG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval'
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT hg) left_mem_uIcc
  have hdiff {s : ℝ} (hs : s ∈ Ioo 0 T) : HasDerivAt G (g s) s := by
    have hnh := Icc_mem_nhds hs.1 hs.2
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hs.1.le (hg.mono (Icc_subset_Icc_right hs.2.le)))
      ⟨Icc 0 T, hnh, hg.aestronglyMeasurable measurableSet_Icc⟩ (hg.continuousAt hnh)
  have ha : AntitoneOn (fun s ↦ f s - G s) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.sub hG)
    · rw [interior_Icc]
      intro s hs
      exact ((hd s hs).choose_spec.1.sub (hdiff hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hd s hs).choose_spec.1.sub (hdiff hs)).deriv]
      exact sub_nonpos.2 (hd s hs).choose_spec.2
  have h := ha (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simpa only [G, intervalIntegral.integral_same, sub_zero, sub_le_iff_le_add] using h

theorem abs_integral_comparison {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ a, HasDerivAt f a s ∧ |a| ≤ g s) :
    |f T| ≤ |f 0| + ∫ s in 0..T, g s := by
  have hp := integral_comparison hT hf hg (fun s hs ↦
    ⟨_, (hd s hs).choose_spec.1, ((abs_le.1 (hd s hs).choose_spec.2).2)⟩)
  have hm := integral_comparison hT hf.neg hg (fun s hs ↦
    ⟨_, (hd s hs).choose_spec.1.neg, neg_le.2 ((abs_le.1 (hd s hs).choose_spec.2).1)⟩)
  apply abs_le.2
  constructor
  · change -f T ≤ -f 0 + _ at hm
    linarith only [hm, neg_le_abs (f 0)]
  · linarith only [hp, le_abs_self (f 0)]

/-- Upper bound extracted after integrating each component on its own characteristic.
There is no time differentiation of the supremum norm. -/
theorem size_le_of_traces {T A : ℝ} (hT : 0 ≤ T) (v : Profiles)
    (hv : ContinuousOn v (Icc 0 T)) (h₀ : size v 0 ≤ A) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ (i : Fin 3) (x₀ : ℝ) (s : ℝ), s ∈ Ioo 0 T →
      ∃ d, HasDerivAt (trace (fun t ↦ v t) i x₀) d s ∧ |d| ≤ g s) :
    size v T ≤ A + ∫ s in 0..T, g s := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  intro x
  apply (pi_norm_le_iff_of_nonempty _).2
  intro i
  let x₀ := x - speeds i*T
  let f := trace (fun t ↦ v t) i x₀
  have hcurve : ContinuousOn (fun t : ℝ ↦ (v t, x₀ + speeds i*t)) (Icc 0 T) :=
    hv.prodMk (by fun_prop)
  have hf : ContinuousOn f (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn (continuous_eval.comp_continuousOn hcurve)
  have h := abs_integral_comparison hT hf hg (hd i x₀)
  have hbase : |f 0| ≤ A := by
    simpa only [f, trace, mul_zero, add_zero] using (component_le_size v 0 x₀ i).trans h₀
  have htarget : f T = v T x i := by simp [f, trace, x₀]
  rw [htarget] at h
  exact h.trans (add_le_add hbase le_rfl)

def vRate (v : Profiles) (s : ℝ) := 326400 * (Tracking.F s * size v s)
def eRate (ε : ℝ) (v e : Profiles) (s : ℝ) :=
  672 * (Tracking.F s * size e s) + 96768 * (size v s * (Tracking.F s)^2) +
    (4800*ε) * (Tracking.F s)^3

/-- Characteristic estimates imply the two separate integral inequalities of Tracking.Input,
with instantaneous spatial norms as the functions V and E. -/
theorem input_of_characteristics {T ε : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    (v e : Profiles) (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hv₀ : size v 0 ≤ 16*ε) (he₀ : size e 0 ≤ 96*ε)
    (dv : ∀ i x₀ s, s ∈ Ioo 0 T → ∃ d,
      HasDerivAt (trace (fun t ↦ v t) i x₀) d s ∧ |d| ≤ vRate v s)
    (de : ∀ i x₀ s, s ∈ Ioo 0 T → ∃ d,
      HasDerivAt (trace (fun t ↦ e t) i x₀) d s ∧ |d| ≤ eRate ε v e s) :
    Tracking.Input ε (size v) (size e) T := by
  have hF : ContinuousOn Tracking.F (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun _ hs ↦ (sub_pos.2 (hs.2.trans_lt hT)).ne')
  have hc₁ := hF.mul (size_continuousOn hv)
  have hc₂ := hF.mul (size_continuousOn he)
  have hc₃ := (size_continuousOn hv).mul (hF.pow 2)
  have hc₄ := hF.pow 3
  have hI (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 T)) :
      IntervalIntegrable f volume 0 T := ContinuousOn.intervalIntegrable_of_Icc hT₀ hc
  have hVi := size_le_of_traces hT₀ v hv hv₀ (g := vRate v) (continuousOn_const.mul hc₁) dv
  have hEi := size_le_of_traces hT₀ e he he₀ (g := eRate ε v e)
    (((continuousOn_const.mul hc₂).add (continuousOn_const.mul hc₃)).add
      (continuousOn_const.mul hc₄)) de
  unfold Tracking.Input
  refine ⟨by simpa only [vRate, intervalIntegral.integral_const_mul] using hVi, ?_⟩
  let a := fun s ↦ 672 * (Tracking.F s * size e s)
  let b := fun s ↦ 96768 * (size v s * (Tracking.F s)^2)
  let c := fun s ↦ 4800*ε * (Tracking.F s)^3
  have ha : ContinuousOn a (Icc 0 T) := continuousOn_const.mul hc₂
  have hb : ContinuousOn b (Icc 0 T) := continuousOn_const.mul hc₃
  have hc : ContinuousOn c (Icc 0 T) := continuousOn_const.mul hc₄
  change size e T ≤ _ + ∫ s in 0..T, a s + b s + c s at hEi
  rw [intervalIntegral.integral_add (hI (fun s ↦ a s + b s) (ha.add hb)) (hI _ hc),
    intervalIntegral.integral_add (hI _ ha) (hI _ hb)] at hEi
  simp only [a, b, c, intervalIntegral.integral_const_mul] at hEi
  linarith only [hEi]

/-- The profile used in the physical time and spatial coordinates. -/
def approxField (ε : ℝ) (b : Field 3) (s x : ℝ) : V :=
  Resonance.approximate (b s x) (x/ε) (s/ε) ε

theorem approximate_trace {ε s x₀ F : ℝ} (b : Field 3) (i : Fin 3) (db : V)
    (hε : 0 < ε) (hF : 0 ≤ F) (hsmall : ε*F ≤ 1)
    (hb : ∀ j, HasDerivAt (fun t ↦ b t (x₀ + speeds i*t) j) (db j) s)
    (henv : db i = Resonance.coeff (b s (x₀ + speeds i*s)) (Resonance.carrier i))
    (hm : ∀ j, |b s (x₀ + speeds i*s) j| ≤ Resonance.mass j * F)
    (hd : ∀ j, |db j| ≤ 3 * Resonance.mass j * F^2) :
    ∃ d, HasDerivAt (trace (approxField ε b) i x₀) d s ∧
      |d - Resonance.quadratic (approxField ε b s (x₀ + speeds i*s)) / 16| ≤ 4800*ε*F^3 := by
  let x := x₀ + speeds i*s
  let B := fun u : ℝ ↦ b (s+u) (x₀ + speeds i*(s+u))
  have hB0 : B 0 = b s x := by simp [B, x]
  have hB (j : Fin 3) : HasDerivAt (fun u ↦ B u j) (db j) 0 := by
    apply HasDerivAt.comp_const_add (f := fun t ↦ b t (x₀ + speeds i*t) j) s 0
    simpa using hb j
  let q := fun u ↦ Resonance.approximate (B u) (x/ε + speeds i*u/ε) (s/ε + u/ε) ε i
  let f := trace (approxField ε b) i x₀
  have heq : (fun u ↦ f (s+u)) = q := by
    funext u
    unfold f trace approxField q B x
    congr 2 <;> ring
  have hprofile : DifferentiableAt ℝ
      (fun u ↦ Resonance.profile (B u) (x/ε + speeds i*u/ε) (s/ε + u/ε) i) 0 := by
    apply (hB i).differentiableAt.mul
    unfold Resonance.mode
    fun_prop
  have hc := Resonance.modulated_corrector B db hB i (x/ε) (s/ε) ε hε.ne'
  have hq : DifferentiableAt ℝ q 0 := hprofile.add hc.differentiableAt
  have hres := Resonance.residual_bound B db hB i (by simpa only [hB0] using henv)
    (x/ε) (s/ε) ε F hε hF hsmall (by simpa only [hB0] using hm) hd
  refine ⟨deriv q 0, ?_, ?_⟩
  · have hinc : HasDerivAt (fun u ↦ f (s+u)) (deriv q 0) (s-s) := by
      rw [heq, sub_self]
      exact hq.hasDerivAt
    have hh := hinc.comp_sub_const s s
    have hback : (fun u ↦ f (s+(u-s))) = f := by
      funext u
      congr 1
      ring
    rw [hback] at hh
    exact hh
  · simpa only [approxField, q, hB0, x] using hres

theorem approximate_point_bound {ε F : ℝ} {b : V} (x τ : ℝ) (hε : 0 ≤ ε) (hF : 1 ≤ F)
    (hsmall : 80*ε*F^2 ≤ 1/2) (hb : ∀ j, |b j| ≤ Resonance.mass j * F) (i : Fin 3) :
    |Resonance.approximate b x τ ε i| ≤ 48*F := by
  have hm : Resonance.mass i ≤ 32 := by fin_cases i <;> norm_num [Resonance.mass]
  have hg : |Resonance.profile b x τ i| ≤ 32*F :=
    (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((hb i).trans (mul_le_mul_of_nonneg_right hm (by linarith))))
  have hc := mul_le_mul_of_nonneg_left (Resonance.corrector_bound b F hb x τ i) hε
  unfold Resonance.approximate
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hε]
  linarith only [hg, hc, hsmall, hF]

theorem p_trace_deriv (Y p : Compatibility.SF) (i : Fin 3) (x₀ s : ℝ)
    (hp : DifferentiableAt ℝ (fun z ↦ p z i) (s, x₀ + speeds i*s))
    (he : Compatibility.GradientEquation Y p (s, x₀ + speeds i*s)) :
    HasDerivAt (trace (fun t x ↦ p (t,x)) i x₀)
      (Compatibility.coefficient (Y (s, x₀ + speeds i*s)) i *
        Resonance.quadratic (p (s, x₀ + speeds i*s))) s := by
  have hc : HasDerivAt (fun t : ℝ ↦ (t, x₀ + speeds i*t)) (1, speeds i) s := by
    simpa using (hasDerivAt_id s).prodMk (((hasDerivAt_id s).const_mul (speeds i)).const_add x₀)
  have hd := hp.hasFDerivAt.comp_hasDerivAt s hc
  change HasDerivAt (trace (fun t x ↦ p (t,x)) i x₀)
    (Compatibility.d (1, speeds i) (fun z ↦ p z i) (s, x₀ + speeds i*s)) s at hd
  rw [he i] at hd
  exact hd

/-- Pointwise error estimate for the difference of the actual and approximate characteristic
derivatives. Only the state-coefficient bounds, the profile bounds and the actual residual enter. -/
private theorem error_algebra {p a : V} {C d F Vn En ε : ℝ}
    (hC : |C| ≤ 1) (hδ : |C - 1/16| ≤ 7*Vn)
    (hp : ∀ j, |p j| ≤ 64*F) (ha : ∀ j, |a j| ≤ 48*F)
    (he : ∀ j, |p j - a j| ≤ En) (hV : 0 ≤ Vn)
    (hr : |d - Resonance.quadratic a / 16| ≤ 4800*ε*F^3) :
    |C * Resonance.quadratic p - d| ≤ 672*(F*En) + 96768*(Vn*F^2) + 4800*ε*F^3 := by
  have hq := Resonance.quadratic_difference p a (64*F) (48*F) En hp ha he
  have h₀ : |Resonance.quadratic a| ≤ 6*(48*F)*(48*F) := by
    simpa [Resonance.quadratic] using Resonance.quadratic_difference a 0 (48*F) 0 (48*F) ha
      (fun _ ↦ by simp) (fun j ↦ by simpa using ha j)
  have ht₁ : |C * (Resonance.quadratic p - Resonance.quadratic a)| ≤ 672*(F*En) := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right hC (abs_nonneg _)).trans (by simpa using hq)).trans
      (le_of_eq (by ring))
  have ht₂ : |(C - 1/16) * Resonance.quadratic a| ≤ 96768*(Vn*F^2) := by
    rw [abs_mul]
    exact (mul_le_mul hδ h₀ (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hid : C * Resonance.quadratic p - d =
      (C*(Resonance.quadratic p - Resonance.quadratic a) + (C-1/16)*Resonance.quadratic a)
        - (d - Resonance.quadratic a / 16) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht₁ ht₂)) hr)

/-- Values and actual derivatives of the envelope on one characteristic. -/
def EnvelopeAt (b : Field 3) (i : Fin 3) (s x₀ : ℝ) : Prop :=
  (∀ j, |b s (x₀ + speeds i*s) j| ≤ Resonance.mass j * Tracking.F s) ∧
  ∃ db : V, (∀ j, HasDerivAt (fun t ↦ b t (x₀ + speeds i*t) j) (db j) s) ∧
    db i = Resonance.coeff (b s (x₀ + speeds i*s)) (Resonance.carrier i) ∧
    ∀ j, |db j| ≤ 3 * Resonance.mass j * (Tracking.F s)^2

theorem error_trace_of_equation {T ε s : ℝ} (hT : T < 1) (hε : 0 < ε)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3) (i : Fin 3) (x₀ : ℝ)
    (hs : s ∈ Ioo 0 T) (henv : EnvelopeAt b i s x₀)
    (hsmall : ε * Tracking.F s ≤ 1) (hcorr : 80*ε*(Tracking.F s)^2 ≤ 1/2)
    (hErr : size e s < 1)
    (heq : ∀ r ∈ Icc 0 T, ∀ y, e r y = p (r,y) - approxField ε b r y)
    (hp : DifferentiableAt ℝ (fun z ↦ p z i) (s, x₀ + speeds i*s))
    (hevol : Compatibility.GradientEquation Y p (s, x₀ + speeds i*s))
    (hC : |Compatibility.coefficient (Y (s,x₀ + speeds i*s)) i| ≤ 1)
    (hCδ : |Compatibility.coefficient (Y (s,x₀ + speeds i*s)) i - 1/16| ≤ 7*size v s) :
    ∃ d, HasDerivAt (trace (fun t ↦ e t) i x₀) d s ∧ |d| ≤ eRate ε v e s := by
  let x := x₀ + speeds i*s
  let a := approxField ε b s x
  have hF := Tracking.one_le_F (show s ∈ Ico 0 1 from ⟨hs.1.le, hs.2.trans hT⟩)
  obtain ⟨hm, db, hdb, henv, hd⟩ := henv
  obtain ⟨dA, hA, hres⟩ := approximate_trace b i db hε (by linarith : 0 ≤ Tracking.F s)
    hsmall hdb henv hm hd
  have hp' := p_trace_deriv Y p i x₀ s hp hevol
  have hnear : trace (fun t ↦ e t) i x₀ =ᶠ[𝓝 s]
      (fun r ↦ trace (fun t y ↦ p (t,y)) i x₀ r - trace (approxField ε b) i x₀ r) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    simp only [trace, heq r hr, Pi.sub_apply]
  refine ⟨_, (hp'.sub hA).congr_of_eventuallyEq hnear, ?_⟩
  have hecomp (j : Fin 3) : |p (s,x) j - a j| ≤ size e s := by
    simpa only [heq s ⟨hs.1.le, hs.2.le⟩ x, Pi.sub_apply] using component_le_size e s x j
  have hacomp (j : Fin 3) : |a j| ≤ 48 * Tracking.F s :=
    approximate_point_bound (x/ε) (s/ε) hε.le hF hcorr hm j
  have hpcomp (j : Fin 3) : |p (s,x) j| ≤ 64 * Tracking.F s := by
    have hb := abs_add_le (p (s,x) j - a j) (a j)
    rw [sub_add_cancel] at hb
    linarith only [hb, hecomp j, hacomp j, hErr, hF]
  exact error_algebra hC hCδ hpcomp hacomp hecomp (norm_nonneg _) hres

/-- The error derivative is obtained from the genuine augmented gradient equation and the
modulated envelope. Only the state-coordinate characteristic estimate remains a separate input. -/
theorem input_of_packet_equations {T ε : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 < ε)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3)
    (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hv₀ : size v 0 ≤ 16*ε) (he₀ : size e 0 ≤ 96*ε)
    (heq : ∀ r ∈ Icc 0 T, ∀ y, e r y = p (r,y) - approxField ε b r y)
    (hsmall : ∀ s ∈ Ioo 0 T, ε * Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2)
    (hErr : ∀ s ∈ Ioo 0 T, size e s < 1)
    (henv : ∀ i x₀ s, s ∈ Ioo 0 T → EnvelopeAt b i s x₀)
    (hp : ∀ s ∈ Ioo 0 T, ∀ x i, DifferentiableAt ℝ (fun z ↦ p z i) (s,x))
    (hgrad : ∀ s ∈ Ioo 0 T, ∀ x, Compatibility.GradientEquation Y p (s,x))
    (hcoeff : ∀ s ∈ Ioo 0 T, ∀ x i, |Compatibility.coefficient (Y (s,x)) i| ≤ 1 ∧
      |Compatibility.coefficient (Y (s,x)) i - 1/16| ≤ 7 * size v s)
    (dv : ∀ i x₀ s, s ∈ Ioo 0 T → ∃ d,
      HasDerivAt (trace (fun t ↦ v t) i x₀) d s ∧ |d| ≤ vRate v s) :
    Tracking.Input ε (size v) (size e) T := by
  apply input_of_characteristics hT₀ hT v e hv he hv₀ he₀ dv
  intro i x₀ s hs
  exact error_trace_of_equation hT hε Y p v e b i x₀ hs (henv i x₀ s hs)
    (hsmall s hs).1 (hsmall s hs).2 (hErr s hs) heq (hp s hs _ i) (hgrad s hs _)
    (hcoeff s hs _ i).1 (hcoeff s hs _ i).2

theorem p_bound_of_error {ε F τ ξ : ℝ} {p b e : V} (hε : 0 ≤ ε) (hF : 1 ≤ F)
    (hsmall : 80*ε*F^2 ≤ 1/2) (hm : ∀ j, |b j| ≤ Resonance.mass j * F)
    (he : e = p - Resonance.approximate b ξ τ ε) (hE : ‖e‖ ≤ 1) :
    ‖p‖ ≤ 64*F := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro j
  change |p j| ≤ 64*F
  have hae := approximate_point_bound ξ τ hε hF hsmall hm j
  have hdiff : |p j - Resonance.approximate b ξ τ ε j| ≤ 1 := by
    rw [he] at hE
    exact (norm_le_pi_norm _ j).trans hE
  have ht := abs_add_le (p j - Resonance.approximate b ξ τ ε j) (Resonance.approximate b ξ τ ε j)
  rw [sub_add_cancel] at ht
  linarith only [ht, hdiff, hae, hF]

/-- The actual spatial derivative is recovered by inverting the characteristic frame. -/
theorem chart_dx_of_compatibility (Y p : Compatibility.SF) (z : Compatibility.TX)
    (hp : p z = Compatibility.actualGradient Y z) :
    Compatibility.dx Y z = (Geometry.coeff (Y z)).Rhat.mulVec (p z) := by
  let k := Geometry.coeff (Y z)
  have h := Geometry.Coeff.left_right k (ne_of_gt (zero_lt_one.trans (Geometry.chart_r_bounds _).1))
  have hh : k.Rhat * k.Lhat = 1 := mul_eq_one_comm.1 h
  change Compatibility.dx Y z = k.Rhat.mulVec (p z)
  rw [hp]
  change Compatibility.dx Y z = k.Rhat.mulVec (k.Lhat.mulVec (Compatibility.dx Y z))
  rw [Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]

private theorem state_trace (T s x₀ : ℝ) (i : Fin 3) (Y p : Compatibility.SF)
    (v : Profiles) (hs : s ∈ Ioo 0 T)
    (hstate : ∀ r ∈ Icc 0 T, ∀ x, Y (r,x) = Bounds.base.mulVec (v r x))
    (hY : DifferentiableAt ℝ Y (s,x₀ + speeds i*s))
    (ht : Compatibility.TimeEquation Y p (s,x₀ + speeds i*s))
    (hgrad : p (s,x₀ + speeds i*s) = Compatibility.actualGradient Y (s,x₀ + speeds i*s))
    (hp : ‖p (s,x₀ + speeds i*s)‖ ≤ 64 * Tracking.F s) :
    ∃ d, HasDerivAt (trace (fun t ↦ v t) i x₀) d s ∧ |d| ≤ vRate v s := by
  let z := (s, x₀ + speeds i*s)
  let k := Geometry.coeff (Y z)
  let D := Geometry.Coeff.speeds
  let Q := fun w ↦ Bounds.baseInv.mulVec (k.Rhat.mulVec w)
  let d := (D.mulVec (Q (p z)) - Q (D.mulVec (p z))) i
  have hc : HasDerivAt (fun t : ℝ ↦ (t, x₀ + speeds i*t)) (1, speeds i) s := by
    simpa using (hasDerivAt_id s).prodMk (((hasDerivAt_id s).const_mul (speeds i)).const_add x₀)
  have hline := hY.hasFDerivAt.comp_hasDerivAt s hc
  change HasDerivAt (fun t ↦ Y (t, x₀ + speeds i*t)) (Compatibility.d (1, speeds i) Y z) s at hline
  rw [Compatibility.char_decomp, ht, chart_dx_of_compatibility Y p z hgrad] at hline
  let w := -(k.Rhat.mulVec (D.mulVec (p z))) + speeds i • (k.Rhat.mulVec (p z))
  have hrow : HasDerivAt (fun t ↦ Bounds.baseInv.mulVec (Y (t, x₀ + speeds i*t)) i)
      (Bounds.baseInv.mulVec w i) s :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ ((hasDerivAt_pi.1 hline) j).const_mul _)
  have hnear : trace (fun t ↦ v t) i x₀ =ᶠ[𝓝 s]
      (fun t ↦ Bounds.baseInv.mulVec (Y (t, x₀ + speeds i*t)) i) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    simp only [trace, hstate t ht, Bounds.base_cancel]
  have hdiag (q : V) : D.mulVec q i = speeds i * q i := by
    fin_cases i <;> simp [D, Geometry.Coeff.speeds, speeds, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hd : Bounds.baseInv.mulVec w i = d := by
    simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, d, Pi.sub_apply, hdiag, Q]
    ring
  refine ⟨d, hd ▸ hrow.congr_of_eventuallyEq hnear, ?_⟩
  have hbound := Bounds.state_velocity_bound (v s z.2) (p z)
  rw [← hstate s ⟨hs.1.le, hs.2.le⟩ z.2] at hbound
  have hd' : |d| ≤ 90*‖v s z.2‖*‖p z‖ := (norm_le_pi_norm _ i).trans hbound
  have hv : ‖v s z.2‖ ≤ size v s := (v s).norm_coe_le_norm _
  have hF : 0 ≤ Tracking.F s := (norm_nonneg _).trans hp |> fun h ↦ by linarith only [h]
  have hV : 0 ≤ size v s := norm_nonneg _
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 90))
    hp (norm_nonneg _) (by positivity)
  change |d| ≤ 326400 * (Tracking.F s * size v s)
  nlinarith only [hd', hprod, mul_nonneg hF hV]

/-- Compatibility and the chart time equation supply the remaining state tracking bound as
well. This theorem does not assume bounds on either characteristic derivative. -/
theorem input_of_compatible_packet {T ε : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 < ε)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3)
    (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hv₀ : size v 0 ≤ 16*ε) (he₀ : size e 0 ≤ 96*ε)
    (hstate : ∀ r ∈ Icc 0 T, ∀ x, Y (r,x) = Bounds.base.mulVec (v r x))
    (heq : ∀ r ∈ Icc 0 T, ∀ y, e r y = p (r,y) - approxField ε b r y)
    (hsmall : ∀ s ∈ Ioo 0 T, ε * Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2)
    (hErr : ∀ s ∈ Ioo 0 T, size e s < 1)
    (henv : ∀ i x₀ s, s ∈ Ioo 0 T → EnvelopeAt b i s x₀)
    (hY : ∀ s ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ Y (s,x))
    (hp : ∀ s ∈ Ioo 0 T, ∀ x i, DifferentiableAt ℝ (fun z ↦ p z i) (s,x))
    (htime : ∀ s ∈ Ioo 0 T, ∀ x, Compatibility.TimeEquation Y p (s,x))
    (hgrad : ∀ s ∈ Ioo 0 T, ∀ x, Compatibility.GradientEquation Y p (s,x))
    (hproj : ∀ s ∈ Ioo 0 T, ∀ x, p (s,x) = Compatibility.actualGradient Y (s,x)) :
    Tracking.Input ε (size v) (size e) T := by
  apply input_of_packet_equations hT₀ hT hε Y p v e b hv he hv₀ he₀ heq hsmall hErr henv hp hgrad
  · intro s hs x i
    refine ⟨Bounds.coefficient_abs _ _, ?_⟩
    rw [hstate s ⟨hs.1.le, hs.2.le⟩]
    exact (Bounds.coefficient_change _ _).trans
      (mul_le_mul_of_nonneg_left ((v s).norm_coe_le_norm x) (by norm_num))
  · intro i x₀ s hs
    let x := x₀ + speeds i*s
    have heB : ‖e s x‖ ≤ 1 := ((e s).norm_coe_le_norm x).trans (hErr s hs).le
    apply state_trace T s x₀ i Y p v hs hstate (hY s hs _) (htime s hs _) (hproj s hs _)
    exact p_bound_of_error hε.le (Tracking.one_le_F ⟨hs.1.le, hs.2.trans hT⟩)
      (hsmall s hs).2 (henv i x₀ s hs).1 (heq s ⟨hs.1.le, hs.2.le⟩ x) heB

end MajdaGradientBlowup.CharacteristicEstimates
