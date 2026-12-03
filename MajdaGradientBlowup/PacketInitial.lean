import MajdaGradientBlowup.Cutoff
import MajdaGradientBlowup.Residual
import MajdaGradientBlowup.Drivers
import MajdaGradientBlowup.CoefficientBounds
import MajdaGradientBlowup.CharacteristicEstimates

/-! Initial profiles for the augmented system, and estimates in the physical coordinates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators

namespace MajdaGradientBlowup.PacketInitial

def harmonic : Fin 3 → ℝ := ![1,2,1]

def v₀ (ε x : ℝ) : V := fun i ↦
  16*ε*cutoff x*Real.sin (harmonic i*x/ε)

def Y₀ (ε x : ℝ) : V := Bounds.base.mulVec (v₀ ε x)

def p₀ (ε x : ℝ) : V := deriv (v₀ ε) x

def b₀ (x : ℝ) : V := fun i ↦ Resonance.mass i * cutoff x

def augmented₀ (ε x : ℝ) : State 6 :=
  ![Y₀ ε x 0, Y₀ ε x 1, Y₀ ε x 2, p₀ ε x 0, p₀ ε x 1, p₀ ε x 2]

theorem v₀_smooth (ε : ℝ) : ContDiff ℝ ∞ (v₀ ε) := by
  apply contDiff_pi.2
  intro i
  have hχ := Datum.cutoff_smooth
  unfold v₀
  fun_prop

theorem p₀_smooth (ε : ℝ) : ContDiff ℝ ∞ (p₀ ε) := by
  apply ContDiff.deriv'
  simpa using v₀_smooth ε

theorem Y₀_smooth (ε : ℝ) : ContDiff ℝ ∞ (Y₀ ε) := by
  apply contDiff_pi.2
  intro i
  have h := contDiff_pi.1 (v₀_smooth ε)
  change ContDiff ℝ ∞ (fun x ↦ ∑ j : Fin 3, Bounds.base i j * v₀ ε x j)
  exact ContDiff.sum (fun j _ ↦ contDiff_const.mul (h j))

theorem b₀_smooth : ContDiff ℝ ∞ b₀ :=
  contDiff_pi.2 (fun _ ↦ contDiff_const.mul Datum.cutoff_smooth)

theorem augmented₀_smooth (ε : ℝ) : ContDiff ℝ ∞ (augmented₀ ε) := by
  apply contDiff_pi.2
  intro i
  have hy := contDiff_pi.1 (Y₀_smooth ε)
  have hp := contDiff_pi.1 (p₀_smooth ε)
  fin_cases i <;> first | exact hy _ | exact hp _

private theorem Y₀_coordinates (ε x : ℝ) :
    Y₀ ε x = ![0, -(2 * v₀ ε x 0 + v₀ ε x 1)/4, -(2 * v₀ ε x 0)] := by
  ext i
  fin_cases i <;>
    norm_num [Y₀, Bounds.base, Geometry.coeff, Geometry.Coeff.Rhat, Geometry.Coeff.r,
      Geometry.Coeff.s, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v₀, harmonic] <;> ring

theorem physical_initial (ε x : ℝ) : Geometry.chart (Y₀ ε x) = packetDatum ε x := by
  rw [Y₀_coordinates]
  ext i
  fin_cases i <;> simp [Geometry.chart, Geometry.H, Geometry.P, MajdaGradientBlowup.P, packetDatum, v₀, harmonic]
  ring

private theorem matrix_deriv (M : Geometry.Mat) {f : ℝ → V} {df : V} {x : ℝ}
    (h : HasDerivAt f df x) : HasDerivAt (fun y ↦ M.mulVec (f y)) (M.mulVec df) x := by
  apply hasDerivAt_pi.2
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ ((hasDerivAt_pi.1 h) j).const_mul (M i j))

theorem initial_projection (ε x : ℝ) : (Geometry.coeff (Y₀ ε x)).Lhat.mulVec (deriv (Y₀ ε) x) =
    p₀ ε x := by
  have hd := matrix_deriv Bounds.base ((v₀_smooth ε).differentiable (by simp) x).hasDerivAt
  change (Geometry.coeff (Y₀ ε x)).Lhat.mulVec
    (deriv (fun y ↦ Bounds.base.mulVec (v₀ ε y)) x) = _
  rw [hd.deriv, Matrix.mulVec_mulVec, Y₀_coordinates, Geometry.initial_projection, Matrix.one_mulVec]
  rfl

theorem v₀_bound {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : ‖v₀ ε x‖ ≤ 16*ε := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro i
  have hχ := Datum.cutoff_bounds x
  have hχ₀ := hχ.1
  change |16*ε*cutoff x*Real.sin _| ≤ 16*ε
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16*ε*cutoff x)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_of_le_one_right (by positivity) hχ.2)

theorem p₀_formula {ε : ℝ} (hε : 0 < ε) (x : ℝ) (i : Fin 3) :
    p₀ ε x i = 16*ε*deriv cutoff x*Real.sin (harmonic i*x/ε) +
      (16*harmonic i)*cutoff x*Real.cos (harmonic i*x/ε) := by
  have hχ := (Datum.cutoff_smooth.differentiable (by simp) x).hasDerivAt
  have hangle : HasDerivAt (fun y : ℝ ↦ harmonic i*y/ε) (harmonic i/ε) x := by
    simpa using ((hasDerivAt_id x).const_mul (harmonic i)).div_const ε
  have hp := (hχ.const_mul (16*ε)).mul hangle.sin
  have hd := hasDerivAt_pi.1 ((v₀_smooth ε).differentiable (by simp) x).hasDerivAt i
  change p₀ ε x i = _
  rw [show p₀ ε x i = deriv (fun y ↦ v₀ ε y i) x from hd.deriv.symm]
  change deriv (fun y ↦ (16*ε*cutoff y)*Real.sin (harmonic i*y/ε)) x = _
  rw [show deriv (fun y ↦ (16*ε*cutoff y)*Real.sin (harmonic i*y/ε)) x = _ from hp.deriv]
  field_simp [hε.ne']

private theorem profile_initial (ε x : ℝ) (i : Fin 3) :
    Resonance.profile (b₀ x) (x/ε) 0 i =
      (16*harmonic i)*cutoff x*Real.cos (harmonic i*x/ε) := by
  fin_cases i <;> norm_num [Resonance.profile, Resonance.mode, Resonance.carrier, Resonance.wave,
    Resonance.frequency, Resonance.mass, b₀, harmonic]
  ring_nf
  simp

theorem initial_error {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖p₀ ε x - Resonance.approximate (b₀ x) (x/ε) 0 ε‖ ≤ 96*ε := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro i
  have hχ := Datum.cutoff_bounds x
  have hm (j : Fin 3) : |b₀ x j| ≤ Resonance.mass j * 1 := by
    have hmass : 0 ≤ Resonance.mass j := by fin_cases j <;> norm_num [Resonance.mass]
    change |Resonance.mass j * cutoff x| ≤ _
    rw [abs_of_nonneg (mul_nonneg hmass hχ.1), mul_one]
    exact mul_le_of_le_one_right hmass hχ.2
  have hc := Resonance.corrector_bound (b₀ x) 1 hm (x/ε) 0 i
  have ht : |16*ε*deriv cutoff x*Real.sin (harmonic i*x/ε)| ≤ 16*ε := by
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num) hε)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) (Cutoff.cutoff_deriv_le_one x))
  change |p₀ ε x i - Resonance.approximate (b₀ x) (x/ε) 0 ε i| ≤ _
  rw [p₀_formula hε, Resonance.approximate, profile_initial,
    show ∀ a b c : ℝ, a+b-(b+c)=a-c from fun _ _ _ ↦ by ring]
  have hcorr := mul_le_mul_of_nonneg_left hc hε.le
  apply (abs_sub _ _).trans
  rw [abs_mul ε, abs_of_pos hε]
  norm_num at hcorr
  linarith only [ht, hcorr]

private theorem outside_cutoff {x : ℝ} (hx : x ∉ Icc (-3 : ℝ) 3) : cutoff x = 0 :=
  Datum.cutoff_vanishes (by by_contra! h; exact hx (abs_le.mp h.le))

theorem v₀_compact (ε : ℝ) : HasCompactSupport (v₀ ε) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) isClosed_Icc
  intro x hx
  ext i
  simp [v₀, outside_cutoff hx]

theorem Y₀_compact (ε : ℝ) : HasCompactSupport (Y₀ ε) :=
  (v₀_compact ε).comp_left (g := Bounds.base.mulVec) (by simp)

theorem p₀_compact (ε : ℝ) : HasCompactSupport (p₀ ε) := (v₀_compact ε).deriv

theorem b₀_compact : HasCompactSupport b₀ := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) isClosed_Icc
  intro x hx
  ext i
  simp [b₀, outside_cutoff hx]

theorem initial_zero_outside (ε x : ℝ) (hx : 3 < |x|) :
    Y₀ ε x = 0 ∧ p₀ ε x = 0 ∧ b₀ x = 0 := by
  have hloc : v₀ ε =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hx] with y hy
    ext i
    simp [v₀, Datum.cutoff_vanishes hy.le]
  refine ⟨by simp [Y₀, hloc.self_of_nhds], ?_, ?_⟩
  · change deriv (v₀ ε) x = 0
    rw [hloc.deriv_eq, deriv_const]
  · ext i
    simp [b₀, Datum.cutoff_vanishes hx.le]

theorem augmented₀_component_compact (ε : ℝ) (i : Fin 6) :
    HasCompactSupport (fun x ↦ augmented₀ ε x i) := by
  have hy (j : Fin 3) : HasCompactSupport (fun x ↦ Y₀ ε x j) :=
    (Y₀_compact ε).comp_left (g := fun z : V ↦ z j) rfl
  have hp (j : Fin 3) : HasCompactSupport (fun x ↦ p₀ ε x j) :=
    (p₀_compact ε).comp_left (g := fun z : V ↦ z j) rfl
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact hy 2
  · exact hp 0
  · exact hp 1
  · exact hp 2

/-- Jet data for the actual six-component augmented system and three-component envelope. -/
def augmentedJet (ε : ℝ) : Transport.JetSpace 6 := fun i ↦
  Transport.initialProfile (fun x ↦ augmented₀ ε x i)
    ((contDiff_pi.1 (augmented₀_smooth ε) i).of_le (by simp)) (augmented₀_component_compact ε i)

def envelopeJet : Transport.JetSpace 3 := fun i ↦
  Transport.initialProfile (fun x ↦ b₀ x i)
    ((contDiff_pi.1 b₀_smooth i).of_le (by simp))
    (b₀_compact.comp_left (g := fun z : V ↦ z i) rfl)

theorem augmentedJet_value (ε x : ℝ) (i : Fin 6) :
    (augmentedJet ε i).val.1 x = augmented₀ ε x i := rfl

theorem envelopeJet_value (x : ℝ) (i : Fin 3) : (envelopeJet i).val.1 x = b₀ x i := rfl

private theorem P_bound (q : ℝ) : |Geometry.P q| ≤ |q| := by
  have hl : LipschitzWith 1 Geometry.P := lipschitzWith_of_nnnorm_deriv_le
    (fun q ↦ (Geometry.hasDerivAt_P q).differentiableAt) fun q ↦ by
      change ‖deriv Geometry.P q‖ ≤ (1 : ℝ)
      rw [(Geometry.hasDerivAt_P q).deriv, Real.norm_eq_abs]
      exact (Real.abs_tanh_lt_one _).le
  simpa [Real.dist_eq, Geometry.P] using hl.dist_le_mul q 0

theorem physical_state_bound (v : V) (hv : ‖v‖ ≤ 3/40) :
    ‖Geometry.chart (Bounds.base.mulVec v)‖ ≤ 2 := by
  let Y := Bounds.base.mulVec v
  have hψ : |Y 0| ≤ ‖v‖/2 := Bounds.base_psi v
  have hy : |Y 1| ≤ 3*‖v‖/4 := Bounds.base_y v
  have hz : Y 2 = -(v 0 + v 2) := by
    simp [Y, Bounds.base, Geometry.Coeff.Rhat, Geometry.coeff, Geometry.Coeff.r, Geometry.Coeff.s,
      dotProduct, Fin.sum_univ_succ]
    ring
  apply (pi_norm_le_iff_of_nonempty _).2
  intro i
  fin_cases i
  · change |Geometry.H (Y 0) + Geometry.P (Y 0 + Y 1) + Geometry.P (Y 0 - Y 1)| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    have hH : |Geometry.H (Y 0)| ≤ 5*|Y 0| := by
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      norm_num
      linarith only [P_bound (Y 0)]
    have hm : |Y 0 - Y 1| ≤ |Y 0| + |Y 1| := abs_sub _ _
    linarith only [hH, P_bound (Y 0 + Y 1), P_bound (Y 0 - Y 1), abs_add_le (Y 0) (Y 1),
      hm, hψ, hy, hv]
  · change |Y 1| ≤ 2
    linarith only [hy, hv]
  · change |Y 2| ≤ 2
    rw [hz, abs_neg]
    apply (abs_add_le _ _).trans
    have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v (0 : Fin 3)
    have h2 : |v 2| ≤ ‖v‖ := norm_le_pi_norm v (2 : Fin 3)
    linarith only [h0, h2, hv]

theorem physical_matrix_bound (Y p : V) :
    ‖(Geometry.coeff Y).J.mulVec ((Geometry.coeff Y).Rhat.mulVec p)‖ ≤ 12*‖p‖ := by
  rw [Matrix.mulVec_mulVec]
  exact Bounds.right_bound Y p

/-- Upper bound when p is the projection of the actual physical spatial derivative. -/
theorem gradient_upper {F : ℝ} (Y w p : V)
    (hw : w = (Geometry.coeff Y).J.mulVec ((Geometry.coeff Y).Rhat.mulVec p))
    (hp : ‖p‖ ≤ 64*F) : ‖w‖ ≤ 768*F := by
  rw [hw]
  exact (physical_matrix_bound Y p).trans
    ((mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 12)).trans (le_of_eq (by ring)))

theorem gradient_upper_projected {F : ℝ} (Y w p : V)
    (hp : p = (Geometry.coeff Y).L.mulVec w) (hB : ‖p‖ ≤ 64*F) : ‖w‖ ≤ 768*F := by
  apply gradient_upper Y w p _ hB
  let k := Geometry.coeff Y
  have h := Geometry.Coeff.left_right_physical k
    (ne_of_gt (zero_lt_one.trans (Geometry.chart_r_bounds _).1))
  have hh : (k.J*k.Rhat)*k.L = 1 := mul_eq_one_comm.1 h
  change w = k.J.mulVec (k.Rhat.mulVec p)
  rw [hp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]

/-- Center estimate extracted from the stationary envelope component and the actual projected
physical derivative. No assumption about a supremum attaining its value is needed. -/
theorem gradient_lower {ε F τ : ℝ} (Y w p b : V) (hε : 0 ≤ ε)
    (hp : p = (Geometry.coeff Y).L.mulVec w) (hb : b 1 = 32*F)
    (hm : ∀ i, |b i| ≤ Resonance.mass i * F)
    (hc : 80*ε*F^2 ≤ 1/2)
    (he : ‖p - Resonance.approximate b 0 τ ε‖ ≤ 1/2) :
    (32*F-1)/6 ≤ ‖w‖ := by
  have hprof : Resonance.profile b 0 τ 1 = 32*F := by
    simp [Resonance.profile, Resonance.mode, Resonance.carrier, Resonance.wave,
      Resonance.frequency, hb]
  have hcor : |ε*Resonance.corrector b 0 τ 1| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg hε]
    calc
      _ ≤ ε*(80*F^2) := mul_le_mul_of_nonneg_left (Resonance.corrector_bound b F hm 0 τ 1) hε
      _ ≤ 1/2 := by linarith only [hc]
  have he' : |p 1 - Resonance.approximate b 0 τ ε 1| ≤ 1/2 :=
    (norm_le_pi_norm (p - Resonance.approximate b 0 τ ε) (1 : Fin 3)).trans he
  have hrow : |p 1| ≤ 6*‖w‖ := (norm_le_pi_norm p (1 : Fin 3)).trans
    (by rw [hp]; exact Bounds.left_bound Y w)
  unfold Resonance.approximate at he'
  rw [hprof] at he'
  linarith only [hrow, le_abs_self (p 1), (abs_le.1 hcor).1, (abs_le.1 he').1]

open CharacteristicEstimates

/-- Initialize the exact instantaneous norms used by the characteristic comparison. -/
theorem initial_sizes {ε : ℝ} (hε : 0 < ε) (v e : Profiles)
    (hv : ∀ x, v 0 x = v₀ ε x)
    (he : ∀ x, e 0 x = p₀ ε x - Resonance.approximate (b₀ x) (x/ε) 0 ε) :
    size v 0 ≤ 16*ε ∧ size e 0 ≤ 96*ε := by
  refine ⟨BoundedContinuousFunction.norm_le_of_nonempty.2 (fun x ↦ ?_),
    BoundedContinuousFunction.norm_le_of_nonempty.2 (fun x ↦ ?_)⟩
  · rw [hv]
    exact v₀_bound hε.le x
  · rw [he]
    exact initial_error hε x

/-- Estimates along the whole available packet: equations and compatibility need to be
established only on the earlier strips satisfying the strict bootstrap inequalities. -/
theorem packet_tracking {S T ε : ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3)
    (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hvinit : ∀ x, v 0 x = v₀ ε x) (hpinit : ∀ x, p (0,x) = p₀ ε x)
    (hbinit : ∀ x, b 0 x = b₀ x)
    (hstate : ∀ r ∈ Icc 0 T, ∀ x, Y (r,x) = Bounds.base.mulVec (v r x))
    (heq : ∀ r ∈ Icc 0 T, ∀ x, e r x = p (r,x) - approxField ε b r x)
    (henv : ∀ i x₀ s, s ∈ Ioo 0 T → EnvelopeAt b i s x₀)
    (hY : ∀ s ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ Y (s,x))
    (hp : ∀ s ∈ Ioo 0 T, ∀ x i, DifferentiableAt ℝ (fun z ↦ p z i) (s,x))
    (hevol : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, size v s < 3/20 ∧ size e s < 1) →
      ∀ s ∈ Ioo 0 r, ∀ x, Compatibility.TimeEquation Y p (s,x) ∧
        Compatibility.GradientEquation Y p (s,x) ∧ p (s,x) = Compatibility.actualGradient Y (s,x)) :
    ∀ s ∈ Icc 0 T, size v s ≤ 16*ε*(Tracking.F s)^326400 ∧
      size e s ≤ 1553184*ε*(Tracking.F s)^326402 ∧
      size v s ≤ 3/40 ∧ size e s ≤ 1/2 ∧ ε*Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
  have hstart := initial_sizes hε v e hvinit (fun x ↦ by
    rw [heq 0 ⟨le_rfl, hT₀⟩ x, hpinit, approxField, hbinit, zero_div])
  have hz := Tracking.threshold_power (t := 0) (show 0 ∈ Icc 0 S from ⟨le_rfl, hT₀.trans hTS⟩)
    hS hε.le hf (n := 0) (by decide)
  simp only [pow_zero, mul_one] at hz
  apply Tracking.closed_bootstrap hT₀ hTS hS hε.le hf (size_continuousOn hv) (size_continuousOn he)
    ⟨by linarith only [hstart.1, hz], by linarith only [hstart.2, hz]⟩
  intro r hr hstrict
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  have hsub' : Ioo 0 r ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le hr.2⟩
  have hsmall (s : ℝ) (hs : s ∈ Ioo 0 r) :
      ε * Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
    have hsS : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le.trans (hr.2.trans hTS)⟩
    have h₁ := Tracking.threshold_power hsS hS hε.le hf (show 1 ≤ 326402 by decide)
    have h₂ := Tracking.threshold_power hsS hS hε.le hf (show 2 ≤ 326402 by decide)
    rw [pow_one] at h₁
    exact ⟨h₁.trans (by norm_num), by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 80)).trans (by norm_num)⟩
  have hm := hevol r hr hstrict
  exact input_of_compatible_packet hr.1 (hr.2.trans_lt (hTS.trans_lt hS)) hε Y p v e b
    (hv.mono hsub) (he.mono hsub) hstart.1 hstart.2
    (fun s hs ↦ hstate s (hsub hs)) (fun s hs ↦ heq s (hsub hs)) hsmall
    (fun s hs ↦ (hstrict s ⟨hs.1.le, hs.2.le⟩).2) (fun i x₀ s hs ↦ henv i x₀ s (hsub' hs))
    (fun s hs ↦ hY s (hsub' hs)) (fun s hs ↦ hp s (hsub' hs))
    (fun s hs x ↦ (hm s hs x).1) (fun s hs x ↦ (hm s hs x).2.1) (fun s hs x ↦ (hm s hs x).2.2)

end MajdaGradientBlowup.PacketInitial
