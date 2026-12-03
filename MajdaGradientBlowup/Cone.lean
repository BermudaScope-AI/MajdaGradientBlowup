import MajdaGradientBlowup.CharacteristicEstimates
import MajdaGradientBlowup.Drivers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniqueness in a backward characteristic cone and exterior support of an augmented packet. -/

noncomputable section
open Set Filter
open scoped Topology

namespace MajdaGradientBlowup.Cone

def backwardCone (T X : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc 0 T ∧ |z.2 - X| ≤ T - z.1}

theorem vertex_mem {T X : ℝ} (hT : 0 ≤ T) : (T,X) ∈ backwardCone T X := by
  exact ⟨⟨hT, le_rfl⟩, by simp⟩

theorem cone_compact (T X : ℝ) : IsCompact (backwardCone T X) := by
  have hc : IsClosed (backwardCone T X) :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_le
      (by fun_prop : Continuous (fun z : ℝ × ℝ ↦ |z.2-X|))
      (by fun_prop : Continuous (fun z : ℝ × ℝ ↦ T-z.1)))
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
    (show backwardCone T X ⊆ Icc 0 T ×ˢ Icc (X-T) (X+T) from ?_)
  intro z hz
  have ha := abs_le.1 hz.2
  exact ⟨hz.1, by linarith [ha.1,hz.1.1], by linarith [ha.2,hz.1.1]⟩

theorem stays_in_cone {T X c t x s : ℝ} (hc : |c| ≤ 1) (ht : (t,x) ∈ backwardCone T X)
    (hs : s ∈ Icc 0 t) : (s, x-c*t+c*s) ∈ backwardCone T X := by
  refine ⟨⟨hs.1, hs.2.trans ht.1.2⟩, ?_⟩
  have hdist : x-c*t+c*s-X = (x-X)-c*(t-s) := by ring
  rw [hdist]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
  have h := mul_le_mul_of_nonneg_right hc (sub_nonneg.2 hs.2)
  linarith only [ht.2, h]

/-- On every backward cone, vanishing initial values and the homogeneous characteristic
bound force a zero solution. The norm is the finite-dimensional maximum norm. -/
theorem zero_on_backwardCone {m : ℕ} [Nonempty (Fin m)] {T X L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (c : State m) (hc : ∀ i, |c i| ≤ 1) (w : (ℝ × ℝ) → State m)
    (hw : ContinuousOn w (backwardCone T X))
    (h₀ : ∀ y, |y-X| ≤ T → w (0,y) = 0)
    (hd : ∀ (i : Fin m) (x₀ s : ℝ), s ∈ Ioo 0 T → (s, x₀+c i*s) ∈ backwardCone T X →
      ∃ d, HasDerivAt (fun r ↦ w (r,x₀+c i*r) i) d s ∧ |d| ≤ L*‖w (s,x₀+c i*s)‖) :
    ∀ z ∈ backwardCone T X, w z = 0 := by
  let φ := fun z : ℝ × ℝ ↦ Real.exp (-(L*z.1)) * ‖w z‖
  have hφ : ContinuousOn φ (backwardCone T X) :=
    (by fun_prop : ContinuousOn (fun z : ℝ × ℝ ↦ Real.exp (-(L*z.1))) (backwardCone T X)).mul hw.norm
  obtain ⟨z, hz, hmax⟩ := (cone_compact T X).exists_isMaxOn ⟨(T,X), vertex_mem hT⟩ hφ
  let M := φ z
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hid (q : ℝ × ℝ) : ‖w q‖ = Real.exp (L*q.1)*φ q := by
    simp [φ, ← mul_assoc, ← Real.exp_add]
  have hweight {q : ℝ × ℝ} (hq : q ∈ backwardCone T X) : ‖w q‖ ≤ Real.exp (L*q.1)*M := by
    rw [hid q]
    exact mul_le_mul_of_nonneg_left (hmax hq) (Real.exp_pos _).le
  have hupper {t x : ℝ} (htx : (t,x) ∈ backwardCone T X) :
      ‖w (t,x)‖ ≤ M*Real.exp (L*t)-M := by
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    let x₀ := x - c i*t
    let P := fun s : ℝ ↦ (s, x₀+c i*s)
    have hP : MapsTo P (Icc 0 t) (backwardCone T X) := fun s hs ↦ stays_in_cone (hc i) htx hs
    have hPc : Continuous P := by dsimp [P]; fun_prop
    have hc' : ContinuousOn (fun s ↦ w (P s) i) (Icc 0 t) :=
      (continuous_apply i).comp_continuousOn (hw.comp hPc.continuousOn hP)
    let g := fun s : ℝ ↦ L * (Real.exp (L*s)*M)
    have hg : Continuous g := by dsimp [g]; fun_prop
    have h := CharacteristicEstimates.abs_integral_comparison htx.1.1 hc' hg.continuousOn
      (fun s hs ↦ by
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le htx.1.2⟩
        have hmem := hP (show s ∈ Icc 0 t from ⟨hs.1.le, hs.2.le⟩)
        obtain ⟨d, hd', hb⟩ := hd i x₀ s hsT hmem
        exact ⟨d, hd', hb.trans (mul_le_mul_of_nonneg_left (hweight hmem) hL)⟩)
    have hzero : w (P 0) = 0 := by
      have hb := (hP (left_mem_Icc.2 htx.1.1)).2
      change |x₀ + c i*0-X| ≤ T-0 at hb
      simpa [P] using h₀ x₀ (by simpa using hb)
    have hPt : P t = (t,x) := by simp [P, x₀]
    have hder (s : ℝ) : HasDerivAt (fun r ↦ M*Real.exp (L*r)) (g s) s := by
      have H := (((hasDerivAt_id s).const_mul L).exp).const_mul M
      convert H using 1 <;> first | rfl | (simp [g]; ring)
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hder s) (hg.intervalIntegrable 0 t)
    rw [hzero, hPt, hInt] at h
    simpa using h
  have hMzero : M = 0 := by
    have hu := hupper hz
    have hsame : ‖w z‖ = Real.exp (L*z.1)*M := hid z
    change ‖w z‖ ≤ M * Real.exp (L*z.1) - M at hu
    linarith only [hM, hsame, hu]
  intro q hq
  apply norm_le_zero_iff.1
  simpa [hMzero] using hweight hq

private theorem abs_speed (i : Fin 3) : |speeds i| ≤ 1 := by
  fin_cases i <;> norm_num [speeds]

private theorem envelope_difference (q r : V) (i : Fin 3) :
    |Drivers.envelope q i - Drivers.envelope r i| ≤ (‖q‖ + ‖r‖)*‖q-r‖ := by
  have h (j k : Fin 3) (d : ℝ) (hd : 1 ≤ d) :
      |q j*q k/d - r j*r k/d| ≤ (‖q‖ + ‖r‖)*‖q-r‖ := by
    have e : q j*q k - r j*r k = (q j-r j)*q k+r j*(q k-r k) := by ring
    have hdj : |q j-r j| ≤ ‖q-r‖ := norm_le_pi_norm (q-r) j
    have hdk : |q k-r k| ≤ ‖q-r‖ := norm_le_pi_norm (q-r) k
    rw [← sub_div, abs_div, abs_of_nonneg (by linarith : 0 ≤ d)]
    apply (div_le_self (abs_nonneg _) hd).trans
    rw [e]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul hdj (show |q k| ≤ ‖q‖ from norm_le_pi_norm q k)
      (abs_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul (show |r j| ≤ ‖r‖ from norm_le_pi_norm r j) hdk
      (abs_nonneg _) (norm_nonneg _)
    linarith only [h₁,h₂]
  fin_cases i
  · exact h 1 2 32 (by norm_num)
  · exact h 0 2 8 (by norm_num)
  · exact h 0 1 32 (by norm_num)

def EnvelopeOn (T X : ℝ) (u : (ℝ × ℝ) → V) : Prop :=
  ∀ i x₀ s, s ∈ Ioo 0 T → (s,x₀ + speeds i*s) ∈ backwardCone T X →
    HasDerivAt (fun r ↦ u (r,x₀ + speeds i*r) i) (Drivers.envelope (u (s,x₀+speeds i*s)) i) s

theorem envelope_agreement {T X : ℝ} (hT : 0 ≤ T) (u v : (ℝ × ℝ) → V)
    (hu : ContinuousOn u (backwardCone T X)) (hv : ContinuousOn v (backwardCone T X))
    (h₀ : ∀ y, |y-X| ≤ T → u (0,y) = v (0,y)) (du : EnvelopeOn T X u) (dv : EnvelopeOn T X v) :
    ∀ z ∈ backwardCone T X, u z = v z := by
  obtain ⟨B, hB⟩ := (cone_compact T X).bddAbove_image (hu.norm.add hv.norm)
  let L := max B 0
  have hzero := zero_on_backwardCone hT (le_max_right B 0) speeds abs_speed (fun z ↦ u z-v z)
    (hu.sub hv) (fun y hy ↦ sub_eq_zero.2 (h₀ y hy))
    (fun i x₀ s hs hcone ↦ by
      let z := (s, x₀+speeds i*s)
      have hL : ‖u z‖ + ‖v z‖ ≤ L := (hB (mem_image_of_mem _ hcone)).trans (le_max_left _ _)
      exact ⟨_, (du i x₀ s hs hcone).sub (dv i x₀ s hs hcone), (envelope_difference (u z) (v z) i).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩)
  exact fun z hz ↦ sub_eq_zero.1 (hzero z hz)

/-- The actual envelope on the central plateau agrees with the spatially constant Riccati
solution. The caller may evaluate the conclusion at the vertex or anywhere else in the cone. -/
theorem envelope_plateau {T X : ℝ} (hT : 0 ≤ T) (ht₁ : T < 1) (hplat : |X|+T ≤ 1)
    (u : (ℝ × ℝ) → V) (hu : ContinuousOn u (backwardCone T X))
    (hu₀ : ∀ y, |y| ≤ 1 → u (0,y) = Resonance.mass) (he : EnvelopeOn T X u) :
    ∀ z ∈ backwardCone T X, u z = (fun i ↦ Resonance.mass i * Tracking.F z.1) := by
  let v := fun z : ℝ × ℝ ↦ (fun i ↦ Resonance.mass i * Tracking.F z.1)
  have hv : ContinuousOn v (backwardCone T X) := continuousOn_pi.2 fun i ↦
    continuousOn_const.mul ((Tracking.F_continuousOn ht₁).comp continuous_fst.continuousOn
      (fun _ hz ↦ hz.1))
  refine envelope_agreement hT u v hu hv ?_ he ?_
  · intro y hy
    have hy' : |y| ≤ 1 := by
      have hs := abs_add_le (y-X) X
      rw [sub_add_cancel] at hs
      linarith
    simpa [v, Tracking.F] using hu₀ y hy'
  · intro i x₀ s hs _
    have hd := (Tracking.power_deriv 1 (hs.2.trans ht₁)).const_mul (Resonance.mass i)
    simp only [pow_one, Nat.cast_one, one_mul] at hd
    change HasDerivAt (fun r ↦ Resonance.mass i * Tracking.F r) _ s
    have heq : Drivers.envelope (v (s,x₀ + speeds i*s)) i =
        Resonance.mass i * (Tracking.F s * Tracking.F s) := by
      fin_cases i
      · change (32*Tracking.F s)*(16*Tracking.F s)/32 = 16*(Tracking.F s*Tracking.F s)
        ring
      · change (16*Tracking.F s)*(16*Tracking.F s)/8 = 32*(Tracking.F s*Tracking.F s)
        ring
      · change (16*Tracking.F s)*(32*Tracking.F s)/32 = 16*(Tracking.F s*Tracking.F s)
        ring
    rw [heq]
    exact hd

/-- Outside the initial support cone, the actual projected gradients vanish. -/
theorem gradient_zero_outside {T X : ℝ} (hT : 0 ≤ T) (hx : 3+T < |X|)
    (Y p : Compatibility.SF) (hp : ContinuousOn p (backwardCone T X))
    (hp₀ : ∀ y, 3 < |y| → p (0,y) = 0)
    (hreg : ∀ i x₀ s, s ∈ Ioo 0 T → (s,x₀+speeds i*s) ∈ backwardCone T X →
      DifferentiableAt ℝ (fun z ↦ p z i) (s,x₀+speeds i*s))
    (heq : ∀ z ∈ backwardCone T X, z.1 ∈ Ioo 0 T → Compatibility.GradientEquation Y p z) :
    ∀ z ∈ backwardCone T X, p z = 0 := by
  obtain ⟨B, hB⟩ := (cone_compact T X).bddAbove_image hp.norm
  let L := 6*max B 0
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (le_max_right _ _)
  apply zero_on_backwardCone hT hL speeds abs_speed p hp
  · intro y hy
    apply hp₀
    have hxy := abs_add_le (X-y) y
    rw [sub_add_cancel, abs_sub_comm X y] at hxy
    linarith only [hx,hy,hxy]
  · intro i x₀ s hs hz
    let z := (s,x₀+speeds i*s)
    have hd := CharacteristicEstimates.p_trace_deriv Y p i x₀ s (hreg _ _ _ hs hz)
      (heq z hz hs)
    refine ⟨_, hd, ?_⟩
    have hq := Resonance.quadratic_difference (p z) 0 ‖p z‖ 0 ‖p z‖
      (fun j ↦ norm_le_pi_norm (p z) j) (fun _ ↦ by simp) (fun j ↦ by simpa using norm_le_pi_norm (p z) j)
    simp only [Resonance.quadratic, Pi.zero_apply, mul_zero, add_zero, sub_zero] at hq
    change |Compatibility.coefficient (Y z) i * Resonance.quadratic (p z)| ≤ L*‖p z‖
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (Bounds.coefficient_abs (Y z) i) (abs_nonneg _)).trans
    rw [one_mul]
    have hbound : ‖p z‖ ≤ max B 0 := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    exact hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num))
      (norm_nonneg _))

/-- Recover the support of the actual state by integrating on the vertical segment once the
projected gradient has been shown to vanish in its backward cone. -/
theorem chart_zero_outside {T X : ℝ} (hT : 0 ≤ T) (Y p : Compatibility.SF)
    (hY : ContinuousOn (fun s ↦ Y (s,X)) (Icc 0 T)) (h₀ : Y (0,X) = 0)
    (hreg : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ Y (s,X))
    (ht : ∀ s ∈ Ioo 0 T, Compatibility.TimeEquation Y p (s,X))
    (hp : ∀ z ∈ backwardCone T X, p z = 0) : Y (T,X) = 0 ∧ Geometry.chart (Y (T,X)) = 0 := by
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r ↦ Y (r,X)) 0 s := by
    have hcone : (s,X) ∈ backwardCone T X :=
      ⟨⟨hs.1.le,hs.2.le⟩, by simpa using (sub_nonneg.2 hs.2.le)⟩
    have hc : HasDerivAt (fun r : ℝ ↦ (r,X)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s X)
    have hd := (hreg s hs).hasFDerivAt.comp_hasDerivAt s hc
    change HasDerivAt (fun r ↦ Y (r,X)) (Compatibility.dt Y (s,X)) s at hd
    rw [ht s hs, hp (s,X) hcone] at hd
    simpa using hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hY hder
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : V)) MeasureTheory.volume 0 T)
  have he : Y (T,X) = 0 := by simpa [h₀] using h.symm
  refine ⟨he, ?_⟩
  rw [he]
  ext i
  fin_cases i <;> simp [Geometry.chart, Geometry.H, Geometry.P]

end MajdaGradientBlowup.Cone
