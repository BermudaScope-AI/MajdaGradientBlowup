import MajdaGradientBlowup.EnvelopeComparison
import MajdaGradientBlowup.EnvelopeData
import MajdaGradientBlowup.Unshift

open Set Filter Metric MeasureTheory
open scoped ZeroAtInfty Topology Interval NNReal ContDiff

noncomputable section
namespace MajdaGradientBlowup.Envelope
open Transport

def weight : V := ![1, 1/2, 1]
def part (sl : Bool) (v : SpatialC1) : C₀(ℝ, ℝ) := if sl then v.val.2 else v.val.1
def weighted (sl : Bool) (v : JetSpace 3) : Profiles 3 := fun i ↦ weight i • part sl (v i)

theorem weighted_cont (sl : Bool) : Continuous (weighted sl) := by
  apply continuous_pi
  intro i
  cases sl <;> unfold weighted part <;> dsimp <;> fun_prop

theorem weighted_point (sl : Bool) (v : JetSpace 3) (i : Fin 3) (x : ℝ) :
    |weight i * (part sl (v i)) x| ≤ ‖weighted sl v‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm ((weighted sl v i).toBCF) x).trans
    (norm_le_pi_norm (weighted sl v) i)

theorem weighted_le {v : JetSpace 3} (sl : Bool) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i x, |weight i * (part sl (v i)) x| ≤ A) : ‖weighted sl v‖ ≤ A := by
  apply (pi_norm_le_iff_of_nonneg hA).2
  intro i
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun x ↦ h i x)

def probe (sl : Bool) (i : Fin 3) (x : ℝ) : JetSpace 3 →L[ℝ] ℝ :=
  weight i • ((if sl then Compatibility.evalSlope x else Compatibility.evalValue x).comp
    (ContinuousLinearMap.proj i))

theorem probe_apply (sl : Bool) (i : Fin 3) (x : ℝ) (v : JetSpace 3) :
    probe sl i x v = weight i*(part sl (v i)) x := by cases sl <;> rfl

theorem envC2 : ContDiff ℝ 2 Drivers.envelope := contDiff_infty.mp Drivers.envelope_smooth 2

structure Evolution (S : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  room : 32*Tracking.F S < radius
  left : ℝ
  left_neg : left < 0
  v : ℝ → JetSpace 3
  initial : v 0 = PacketInitial.envelopeJet
  ode : ∀ t ∈ Ioo left (S+1), HasDerivAt v (jetRhs speeds
    (cutSource Drivers.envelope radius radius_pos)
    (cutSource_smooth envC2 radius radius_pos)
    (by simp [cutSource,Drivers.envelope_zero]) t (v t)) t

theorem evolution_exists {S : ℝ} (hS : S ∈ Ioo 0 1) : Nonempty (Evolution S) := by
  let r := 32*Tracking.F S+1
  have hF := Tracking.F_pos hS.2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨l,hl,v,hv,hd⟩ := cutSource_open_evolution speeds
    envC2 Drivers.envelope_zero r hr
    PacketInitial.envelopeJet S hS.1
  exact ⟨⟨r,hr,by dsimp [r]; linarith,l,hl,v,hv,hd⟩⟩

def values {S : ℝ} (e : Evolution S) (t : ℝ) := ‖weighted false (e.v t)‖
def slopes {S : ℝ} (e : Evolution S) (t : ℝ) := ‖weighted true (e.v t)‖

theorem interval_mem {S t : ℝ} (e : Evolution S) (h : t ∈ Icc 0 S) :
    t ∈ Ioo e.left (S+1) := ⟨e.left_neg.trans_le h.1, by linarith [h.2]⟩

private theorem curve_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} {w : E} {t : ℝ} (h : HasDerivAt v w t) : ContinuousAt v t :=
  h.continuousAt

private theorem clm_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) {v : ℝ → E} {w : E} {t : ℝ} (h : HasDerivAt v w t) :
    HasDerivAt (fun s ↦ l (v s)) (l w) t := l.hasFDerivAt.comp_hasDerivAt t h

theorem continuous_norm {S : ℝ} (e : Evolution S) (sl : Bool) :
    ContinuousOn (fun t ↦ ‖weighted sl (e.v t)‖) (Icc 0 S) :=
  ((weighted_cont sl).comp_continuousOn (fun t ht ↦
    (curve_cont (E := JetSpace 3) (e.ode t (interval_mem e ht))).continuousWithinAt)).norm

theorem norm_integral {S T : ℝ} (e : Evolution S) (sl : Bool) (hT : T ∈ Icc 0 S)
    (A : ℝ) (hA : 0 ≤ A) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hgn : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hinit : ∀ i x, |probe sl i x (e.v 0)| ≤ A)
    (hd : ∀ i x s, s ∈ Ioo 0 T →
      |probe sl i x ((jetRhs speeds (cutSource Drivers.envelope e.radius e.radius_pos)
        (cutSource_smooth envC2 e.radius e.radius_pos)
        (by simp [cutSource,Drivers.envelope_zero]) s (e.v s)))| ≤ g s) :
    ‖weighted sl (e.v T)‖ ≤ A+∫ s in 0..T, g s := by
  have subI : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT.2
  apply weighted_le sl (add_nonneg hA (intervalIntegral.integral_nonneg hT.1 hgn))
  intro i x
  rw [← probe_apply]
  apply (CharacteristicEstimates.abs_integral_comparison hT.1 _ hg _).trans
    (add_le_add (hinit i x) le_rfl)
  · exact (probe sl i x).continuous.comp_continuousOn
      (fun t ht ↦ (curve_cont (E := JetSpace 3) (e.ode t (interval_mem e (subI ht)))).continuousWithinAt)
  · intro s hs
    have hder := clm_curve (E := JetSpace 3) (probe sl i x)
      (e.ode s (interval_mem e (subI ⟨hs.1.le,hs.2.le⟩)))
    exact ⟨_, hder, hd i x s hs⟩

private theorem env_row_bound (p : V) {M : ℝ} (hm : 0 ≤ M) (hp : ∀ j, |weight j*p j| ≤ M)
    (i : Fin 3) : |weight i * Drivers.envelope p i| ≤ M^2/16 := by
  have hp' (j k : Fin 3) :
      |(weight j*p j)*(weight k*p k)| ≤ M^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hp j) (hp k) (abs_nonneg _) hm
  have h1 := hp' 0 1
  have h2 := hp' 0 2
  have h3 := hp' 1 2
  change |(1*p 0)*((1/2)*p 1)| ≤ M^2 at h1
  change |(1*p 0)*(1*p 2)| ≤ M^2 at h2
  change |((1/2)*p 1)*(1*p 2)| ≤ M^2 at h3
  norm_num [abs_mul] at h1 h2 h3
  fin_cases i <;> norm_num [weight, Drivers.envelope, abs_mul, abs_div] <;> nlinarith only [h1,h2,h3]

theorem values_bound {S : ℝ} (e : Evolution S) (hS : 0 < S) (hS' : S < 1) :
    ∀ t ∈ Icc 0 S, values e t ≤ 16*Tracking.F t := by
  apply riccati_compare hS.le hS' (continuous_norm e false) (fun _ _ ↦ norm_nonneg _)
  intro t ht
  apply norm_integral e false ht 16 (by norm_num)
    ((continuous_norm e false).mono (Icc_subset_Icc_right ht.2) |>.pow 2 |>.div_const 16)
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (by norm_num))
  · intro i x
    rw [e.initial, probe_apply]
    change |weight i * PacketInitial.b₀ x i| ≤ 16
    have hx₀ := (Datum.cutoff_bounds x).1
    have hx₁ := (Datum.cutoff_bounds x).2
    fin_cases i <;> norm_num [PacketInitial.b₀, Resonance.mass, weight, abs_mul, abs_of_nonneg hx₀]
      <;> linarith
  · intro i x s hs
    let z := (sample (shiftRow speeds i s (e.v s)) x).1
    have hwd (j : Fin 3) : |weight j*z j| ≤ values e s := by
      exact weighted_point false (e.v s) j (x+(speeds i-speeds j)*s)
    let χ := ballCut (m := 3) e.radius e.radius_pos
    rw [probe_apply]
    change |weight i * ((χ z) * Drivers.envelope z i)| ≤ (values e s)^2/16
    rw [mul_left_comm, abs_mul, abs_of_nonneg (ContDiffBump.nonneg' _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ContDiffBump.le_one _)).trans
      (env_row_bound z (norm_nonneg _) hwd i)

theorem factor_mass (i : Fin 3) : weight i * Resonance.mass i = 16 := by
  fin_cases i <;> norm_num [weight, Resonance.mass]

theorem factor_pos (i : Fin 3) : 0 < weight i := by fin_cases i <;> norm_num [weight]

def phys {S : ℝ} (e : Evolution S) (t x : ℝ) : V := unshift speeds e.v (t,x)

theorem field_bound {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : ℝ) (j : Fin 3) :
    |phys e t x j| ≤ Resonance.mass j*Tracking.F t := by
  have h := (weighted_point false (e.v t) j (x-speeds j*t)).trans (values_bound e hS.1 hS.2 t ht)
  change |weight j * phys e t x j| ≤ _ at h
  rw [abs_mul,abs_of_pos (factor_pos j)] at h
  apply le_of_mul_le_mul_left _ (factor_pos j)
  rw [← mul_assoc,factor_mass]
  exact h

theorem field_inside {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : ℝ) : ‖phys e t x‖ < e.radius := by
  have hF : Tracking.F t ≤ Tracking.F S :=
    inv_anti₀ (sub_pos.mpr hS.2) (by linarith [ht.2])
  apply lt_of_le_of_lt _ e.room
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (Tracking.F_pos hS.2).le)).2
  intro i
  have hm : Resonance.mass i ≤ 32 := by fin_cases i <;> norm_num [Resonance.mass]
  exact (field_bound e hS ht x i).trans (mul_le_mul hm hF
    (Tracking.F_pos (ht.2.trans_lt hS.2)).le (by norm_num))

private theorem source_eq_near (r : ℝ) (hr : 0 < r) {z : V} (hz : ‖z‖ < r) :
    cutSource Drivers.envelope r hr =ᶠ[𝓝 z] Drivers.envelope := by
  have hm : z ∈ ball (0:V) r := mem_ball.mpr (by simpa using hz)
  filter_upwards [isOpen_ball.mem_nhds hm] with q hq
  exact cutSource_agrees Drivers.envelope r hr (le_of_lt (by simpa using mem_ball.mp hq))

private theorem env_row_deriv (p dp : V) (i : Fin 3) :
    fderiv ℝ Drivers.envelope p dp i = Resonance.coeffD p dp (Resonance.carrier i) := by
  have hc (j : Fin 3) : HasDerivAt (fun u : ℝ ↦ (p+u • dp) j) (dp j) 0 := by
    change HasDerivAt (fun u : ℝ ↦ p j + u * dp j) (dp j) 0
    convert! (((hasDerivAt_id (0:ℝ)).mul_const (dp j)).const_add (p j)) using 1
    first | rfl | simp
  have hd := Resonance.coeff_hasDerivAt (fun u : ℝ ↦ p+u • dp) dp hc (Resonance.carrier i)
  have hu : HasDerivAt (fun u : ℝ ↦ p+u • dp) dp 0 := hasDerivAt_pi.mpr hc
  have hh := (envC2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 hu
  have hv := (hasDerivAt_pi.mp hh) i
  have eq (v : V) : Drivers.envelope v i = Resonance.coeff v (Resonance.carrier i) := by
    fin_cases i <;> rfl
  simpa only [zero_smul,add_zero] using
    (show _ = _ from (hv.deriv.symm.trans (by simpa only [Function.comp_def,eq,zero_smul,add_zero]
      using hd.deriv)))

private theorem scaled_slope_rhs (p dp : V) {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hp : ∀ j, |weight j*p j| ≤ A) (hd : ∀ j, |weight j*dp j| ≤ B) (i : Fin 3) :
    |weight i * fderiv ℝ Drivers.envelope p dp i| ≤ A*B/8 := by
  have h (j k : Fin 3) : |(weight j*p j)*(weight k*dp k)| ≤ A*B :=
    (abs_mul ..).le.trans (mul_le_mul (hp j) (hd k) (abs_nonneg _) hA)
  have hb (j k : Fin 3) : |(weight j*p j)*(weight k*dp k) +
      (weight k*p k)*(weight j*dp j)| ≤ 2*(A*B) :=
    (abs_add_le ..).trans (by linarith only [h j k,h k j])
  let j := Resonance.pairL (Resonance.carrier i)
  let k := Resonance.pairR (Resonance.carrier i)
  have heq : weight i * fderiv ℝ Drivers.envelope p dp i =
      ((weight j*p j)*(weight k*dp k)+(weight k*p k)*(weight j*dp j))/16 := by
    rw [env_row_deriv]
    fin_cases i
    · change 1*((dp 1*p 2+p 1*dp 2)/32) = (((1/2)*p 1)*(1*dp 2)+(1*p 2)*((1/2)*dp 1))/16
      ring
    · change (1/2)*((dp 0*p 2+p 0*dp 2)/8) = ((1*p 0)*(1*dp 2)+(1*p 2)*(1*dp 0))/16
      ring
    · change 1*((dp 0*p 1+p 0*dp 1)/32) = ((1*p 0)*((1/2)*dp 1)+((1/2)*p 1)*(1*dp 0))/16
      ring
  rw [heq,abs_div]
  norm_num
  linarith only [hb j k]

theorem slopes_bound {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1) :
    ∀ t ∈ Icc 0 S, slopes e t ≤ 16*(Tracking.F t)^2 := by
  have hF := Tracking.F_continuousOn hS.2
  have hN := continuous_norm e true
  have integ (t) (ht : t ∈ Icc 0 S) :
      slopes e t ≤ 16+∫ s in 0..t, 2*Tracking.F s*slopes e s := by
    apply norm_integral e true ht 16 (by norm_num)
      ((continuousOn_const.mul (hF.mono (Icc_subset_Icc_right ht.2))).mul
        (hN.mono (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ mul_nonneg (mul_nonneg (by norm_num) (Tracking.F_pos ((hs.2.trans ht.2).trans_lt hS.2)).le)
        (norm_nonneg _))
    · intro i x
      rw [e.initial, probe_apply]
      change |weight i * deriv (fun y ↦ PacketInitial.b₀ y i) x| ≤ 16
      have hχ := (Datum.cutoff_smooth.differentiable (n := ∞) (by simp) x).hasDerivAt
      rw [show deriv (fun y ↦ PacketInitial.b₀ y i) x = _ from
        (hχ.const_mul (Resonance.mass i)).deriv, ← mul_assoc, factor_mass, abs_mul]
      norm_num
      linarith [Cutoff.cutoff_deriv_le_one x]
    · intro i x s hs
      let z := sample (shiftRow speeds i s (e.v s)) x
      have htime : s ∈ Icc 0 S := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      have hz : z.1 = phys e s (x+speeds i*s) := by
        ext j
        change (e.v s j).val.1 (x+(speeds i-speeds j)*s) =
          (e.v s j).val.1 (x+speeds i*s-speeds j*s)
        congr 1; ring
      have hdiff := (source_eq_near e.radius e.radius_pos
        (hz.symm ▸ field_inside e hS htime (x+speeds i*s))).fderiv_eq (𝕜 := ℝ)
      have h₁ (j : Fin 3) : |weight j*z.1 j| ≤ 16*Tracking.F s :=
        (weighted_point false (e.v s) j (x+(speeds i-speeds j)*s)).trans
          (values_bound e hS.1 hS.2 s htime)
      have h₂ (j : Fin 3) : |weight j*z.2 j| ≤ slopes e s :=
        weighted_point true (e.v s) j (x+(speeds i-speeds j)*s)
      rw [probe_apply]
      change |weight i * fderiv ℝ (cutSource Drivers.envelope e.radius e.radius_pos) z.1 z.2 i| ≤ _
      rw [hdiff]
      exact (scaled_slope_rhs _ _ (mul_nonneg (by norm_num) (Tracking.F_pos
        (htime.2.trans_lt hS.2)).le) (norm_nonneg _) h₁ h₂ i).trans_eq (by
          simp only [Pi.mul_apply]; ring)
  apply Tracking.compare_integral 2 hS.1.le hS.2 (d := 16) (u := slopes e)
    (g := fun t ↦ 2*Tracking.F t*slopes e t) (W := fun t ↦ 16*(Tracking.F t)^2)
    (W' := fun t ↦ 16*((2:ℝ)*Tracking.F t*(Tracking.F t)^2))
    ((continuousOn_const.mul hF).mul hN) (continuousOn_const.mul (hF.pow 2)) _ integ _ _
  · simp [Tracking.F]
  · intro t ht
    exact (Tracking.power_deriv 2 (ht.2.trans hS.2)).const_mul 16
  · intro t ht
    push_cast
    linarith only [show 2*Tracking.F t*slopes e t =
      16*(2*Tracking.F t*(Tracking.F t)^2)+2*Tracking.F t*(slopes e t-16*(Tracking.F t)^2) by ring]

theorem space_bound {S : ℝ} (e : Evolution S) (hS : S ∈ Ioo 0 1) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : ℝ) (j : Fin 3) :
    |deriv (fun y ↦ phys e t y j) x| ≤ Resonance.mass j*(Tracking.F t)^2 := by
  unfold phys
  rw [(unshift_space speeds e.v t x j).deriv]
  have h := (weighted_point true (e.v t) j (x-speeds j*t)).trans (slopes_bound e hS t ht)
  apply le_of_mul_le_mul_left _ (factor_pos j)
  rw [← mul_assoc,factor_mass]
  simpa only [part, if_true, abs_mul, abs_of_pos (factor_pos j)] using h

end MajdaGradientBlowup.Envelope
