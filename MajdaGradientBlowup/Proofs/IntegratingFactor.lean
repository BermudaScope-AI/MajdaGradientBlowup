import MajdaGradientBlowup.Tracking
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-! v10 R61–R64. Integrating factors are retained inside the error-source integrals. -/
noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup.Tracking
open scoped Topology Interval
namespace MajdaGradientBlowup.Proofs.IntegratingFactor

private theorem weight_derivative (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ (1-s)^n) (-((n:ℝ)*F t)*(1-t)^n) t := by
  cases n with
  | zero => simpa using (hasDerivAt_const t (1:ℝ))
  | succ n =>
    convert ((hasDerivAt_id t).const_sub (1:ℝ)).pow (n+1) using 1 <;> first | rfl |
      (simp only [F,id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
       field_simp [(sub_pos.2 ht).ne'])

private theorem primitive_cont {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (Icc 0 T) := by
  have hi := h.intervalIntegrable_of_Icc (μ := volume) hT
  simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

private theorem primitive_diff {T t : ℝ} (ht : t ∈ Ioo 0 T) {f : ℝ → ℝ}
    (h : ContinuousOn f (Icc 0 T)) : HasDerivAt (fun v ↦ ∫ s in 0..v, f s) (f t) t := by
  have hn := Icc_mem_nhds ht.1 ht.2
  have hi := (h.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Icc 0 T,hn,h.aestronglyMeasurable measurableSet_Icc⟩ (h.continuousAt hn)

/-- Variation of constants for a continuous function satisfying an upper integral
inequality. Differentiation is applied to its integral majorant, so the tracked
function (in particular a running supremum) needs no time derivative. -/
theorem weighted_source (n : ℕ) {T d : ℝ} {u g : ℝ → ℝ}
    (hT₀ : 0 ≤ T) (hT : T < 1) (hu : ContinuousOn u (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, u t ≤ d + ∫ s in 0..t, ((n:ℝ)*F s*u s + g s)) :
    ∀ t ∈ Icc 0 T, u t ≤ (F t)^n * (d + ∫ s in 0..t, (1-s)^n*g s) := by
  let f : ℝ → ℝ := fun s ↦ (n:ℝ)*F s*u s + g s
  let H : ℝ → ℝ := fun t ↦ d + ∫ s in 0..t, f s
  let w : ℝ → ℝ := fun t ↦ (1-t)^n
  let j : ℝ → ℝ := fun t ↦ w t*g t
  let D : ℝ → ℝ := fun t ↦ w t*H t - ∫ s in 0..t, j s
  have hf : ContinuousOn f (Icc 0 T) :=
    ((continuousOn_const.mul (F_continuousOn hT)).mul hu).add hg
  have hH : ContinuousOn H (Icc 0 T) := continuousOn_const.add (primitive_cont hT₀ hf)
  have hw : ContinuousOn w (Icc 0 T) := (continuousOn_const.sub continuousOn_id).pow n
  have hj : ContinuousOn j (Icc 0 T) := hw.mul hg
  have hD : ContinuousOn D (Icc 0 T) := (hw.mul hH).sub (primitive_cont hT₀ hj)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : ∃ v, HasDerivAt D v t ∧ v ≤ 0 := by
    have hw' := weight_derivative n (ht.2.trans hT)
    have hf' : HasDerivAt H (f t) t := (primitive_diff ht hf).const_add d
    refine ⟨_, (hw'.mul hf').sub (primitive_diff ht hj),?_⟩
    have hmaj : u t ≤ H t := hI t ⟨ht.1.le,ht.2.le⟩
    have hg0 : 0 ≤ (n:ℝ)*F t := mul_nonneg (Nat.cast_nonneg _) (F_pos (ht.2.trans hT)).le
    have hw0 : 0 ≤ w t := pow_nonneg (sub_pos.mpr (ht.2.trans hT)).le _
    have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmaj hg0) hw0
    change (-((n:ℝ)*F t)*w t)*H t + w t*((n:ℝ)*F t*u t + g t)-w t*g t ≤ 0
    nlinarith only [hmain]
  have hm : AntitoneOn D (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hD
    · rw [interior_Icc]
      exact fun t ht ↦ (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ (hd t ht).choose_spec.1.deriv.symm ▸ (hd t ht).choose_spec.2
  intro t ht
  have h := hm (left_mem_Icc.mpr hT₀) ht ht.1
  have hzero : D 0 = d := by simp [D,H,w]
  rw [hzero] at h
  have hmul : w t * H t ≤ d + ∫ s in 0..t, j s := by
    dsimp only [D] at h
    linarith only [h]
  have hinv : (F t)^n * w t = 1 := by
    rw [show w t = (1-t)^n from rfl,←mul_pow,F,inv_mul_cancel₀ (sub_pos.mpr (ht.2.trans_lt hT)).ne',one_pow]
  have hwpos : 0 ≤ (F t)^n := pow_nonneg (F_pos (ht.2.trans_lt hT)).le n
  calc
    u t ≤ H t := hI t ht
    _ = ((F t)^n * w t)*H t := by rw [hinv,one_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul hwpos

/-- v10's real-exponent power-integral lemma. -/
theorem power_integral (q : ℝ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    (∫ s in 0..t, (F s)^q) ≤ (F t)^(max q 0) := by
  have hc := F_continuousOn ht.2
  have hF (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < F s := F_pos (hs.2.trans_lt ht.2)
  have hp : ContinuousOn (fun s ↦ (F s)^q) (Icc 0 t) :=
    hc.rpow_const (fun s hs ↦ Or.inl (hF s hs).ne')
  have hbd (s : ℝ) (hs : s ∈ Icc 0 t) : (F s)^q ≤ (F t)^(max q 0) := by
    rcases le_total 0 q with hq | hq
    · rw [max_eq_left hq]
      have hmon : F s ≤ F t := inv_anti₀ (sub_pos.mpr ht.2) (sub_le_sub_left hs.2 _)
      exact Real.rpow_le_rpow (hF s hs).le hmon hq
    · rw [max_eq_right hq,Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_F ⟨hs.1,hs.2.trans_lt ht.2⟩) hq
  calc (∫ s in 0..t, (F s)^q) ≤ ∫ _s in 0..t, (F t)^(max q 0) :=
        intervalIntegral.integral_mono_on ht.1 (hp.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const hbd
       _ ≤ _ := by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (F_pos ht.2).le _) ht.2.le

private theorem weight_cancel {s : ℝ} (hs : s < 1) (n : ℕ) : (1-s)^n*(F s)^n = 1 := by
  rw [←mul_pow,F,mul_inv_cancel₀ (sub_pos.mpr hs).ne',one_pow]

private theorem weight_state {s : ℝ} (hs : s < 1) :
    (1-s)^672 * ((F s)^326400 * (F s)^2) = (F s)^325730 := by
  rw [←pow_add, show (326400+2 : ℕ) = 672+325730 from rfl,
    pow_add (F s) 672 325730,←mul_assoc,weight_cancel hs,one_mul]

private theorem weight_residual {s : ℝ} (hs : s < 1) :
    (1-s)^672 * (F s)^3 = (F s)^(-669 : ℤ) := by
  rw [show (672:ℕ)=669+3 from rfl,pow_add,mul_assoc,weight_cancel hs,mul_one]
  rw [show (-669:ℤ) = -((669:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast, F, inv_pow, inv_inv]

/-- The two R61/R62 source integrals, with the factor F(s)^(-672) still inside.
The varying source is the actual V from the characteristic inequality. -/
theorem gronwallE {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, Input ε V E t) :
    ∀ t ∈ Icc 0 T, E t ≤ (F t)^672 * (96*ε +
      ∫ s in 0..t, (1-s)^672 * (96768*(V s*(F s)^2) + (4800*ε)*(F s)^3)) := by
  let g := fun s ↦ 96768*(V s*(F s)^2) + (4800*ε)*(F s)^3
  have hf := F_continuousOn hT
  have hgc : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul (hV.mul (hf.pow 2))).add (continuousOn_const.mul (hf.pow 3))
  apply weighted_source 672 hT₀ hT hE hgc
  intro t ht
  have hi (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have h1 := hi (fun s ↦ 672*(F s*E s)) (continuousOn_const.mul (hf.mul hE))
  have h2 := hi (fun s ↦ 96768*(V s*(F s)^2)) (continuousOn_const.mul (hV.mul (hf.pow 2)))
  have h3 := hi (fun s ↦ (4800*ε)*(F s)^3) (continuousOn_const.mul (hf.pow 3))
  change E t ≤ 96*ε + ∫ s in 0..t, 672*F s*E s + (96768*(V s*(F s)^2) + (4800*ε)*(F s)^3)
  simp_rw [mul_assoc (672:ℝ)]
  rw [intervalIntegral.integral_add h1 (h2.add h3),intervalIntegral.integral_add h2 h3]
  simp only [intervalIntegral.integral_const_mul]
  linarith only [(hI t ht).2]

theorem state_bound {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    (hV : ContinuousOn V (Icc 0 T)) (hI : ∀ t ∈ Icc 0 T, Input ε V E t) :
    ∀ t ∈ Icc 0 T, V t ≤ 16*ε * (F t)^326400 := by
  intro t ht
  have h0 := weighted_source 326400 (d := 16*ε) (u := V) (g := fun _ ↦ 0)
    hT₀ hT hV continuousOn_const (by
      intro s hs
      simpa only [add_zero,mul_assoc,intervalIntegral.integral_const_mul,Nat.cast_ofNat] using
        (hI s hs).1) t ht
  simpa [mul_comm] using h0

/-- v10 equation R63, with its two actual source exponents 325730 and -669. -/
theorem R63 {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (_hε : 0 ≤ ε)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, Input ε V E t) :
    ∀ t ∈ Icc 0 T, E t ≤ ε*(F t)^672 * (96 +
      (16*96768)*(∫ s in 0..t, (F s)^325730) + 4800*(∫ s in 0..t, (F s)^(-669 : ℤ))) := by
  have hv := state_bound hT₀ hT hV hI
  have hf := F_continuousOn hT
  intro t ht
  let j₁ := fun s ↦ (16*96768*ε)*(F s)^325730
  let j₂ := fun s ↦ (4800*ε)*(F s)^(-669 : ℤ)
  have hi (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hneg : ContinuousOn (fun s ↦ (F s)^(-669:ℤ)) (Icc 0 T) :=
    hf.zpow₀ (-669) (fun s hs ↦ Or.inl (F_pos (hs.2.trans_lt hT)).ne')
  have h1i : IntervalIntegrable j₁ volume 0 t := hi _ (continuousOn_const.mul (hf.pow _))
  have h2i : IntervalIntegrable j₂ volume 0 t := hi _ (continuousOn_const.mul hneg)
  have hw : ContinuousOn (fun s : ℝ ↦ (1-s)^672) (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).pow _
  have H := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (f := fun s ↦ (1-s)^672 * (96768*(V s*(F s)^2) + (4800*ε)*(F s)^3))
    (g := fun s ↦ j₁ s + j₂ s)
    (hi _ (hw.mul ((continuousOn_const.mul (hV.mul (hf.pow 2))).add
          (continuousOn_const.mul (hf.pow 3))))) (h1i.add h2i) (by
      intro s hs
      have hst : s < 1 := (hs.2.trans ht.2).trans_lt hT
      have hVb := hv s ⟨hs.1,hs.2.trans ht.2⟩
      have hb := mul_le_mul_of_nonneg_right hVb (sq_nonneg (F s))
      have hwpos := pow_nonneg (sub_pos.mpr hst).le 672
      have hwm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤96768)) hwpos
      have hstate : (1-s)^672*(96768*(V s*(F s)^2)) ≤ j₁ s := by
        apply hwm.trans_eq
        change _ = (16*96768*ε)*(F s)^325730
        rw [←weight_state hst]
        generalize (1-s)^672 = v
        generalize (F s)^326400 = w
        generalize (F s)^2 = a
        ring
      have hres : (1-s)^672*((4800*ε)*(F s)^3) = j₂ s := by
        change _ = (4800*ε)*(F s)^(-669:ℤ)
        rw [←weight_residual hst]
        ac_rfl
      rw [mul_add,hres]
      exact add_le_add hstate (le_refl _))
  rw [intervalIntegral.integral_add h1i h2i] at H
  simp only [j₁,j₂,intervalIntegral.integral_const_mul] at H
  have hgr := gronwallE hT₀ hT hV hE hI t ht
  apply hgr.trans
  calc
    _ ≤ (F t)^672*(96*ε + ((16*96768*ε)*(∫ s in 0..t, (F s)^325730) +
      (4800*ε)*(∫ s in 0..t, (F s)^(-669:ℤ)))) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) H) (pow_nonneg (F_pos (ht.2.trans_lt hT)).le _)
    _ = _ := by ring

/-- R64 obtained from R63 using the manuscript's two power-integral bounds. -/
theorem tracking_bounds {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 ≤ ε)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hInput : ∀ t ∈ Icc 0 T, Input ε V E t) :
    (∀ t ∈ Icc 0 T, V t ≤ 16*ε * (F t)^326400) ∧
    (∀ t ∈ Icc 0 T, E t ≤ 1553184*ε * (F t)^326402) := by
  refine ⟨state_bound hT₀ hT hV hInput,?_⟩
  intro t ht
  have htime : t ∈ Ico 0 1 := ⟨ht.1,ht.2.trans_lt hT⟩
  have hA := power_integral ((325730:ℕ):ℝ) htime
  rw [max_eq_left (Nat.cast_nonneg _)] at hA
  simp only [Real.rpow_natCast] at hA
  have hB := power_integral ((-669:ℤ):ℝ) htime
  rw [max_eq_right (by norm_num),Real.rpow_zero] at hB
  simp only [Real.rpow_intCast] at hB
  have h := R63 hT₀ hT hε hV hE hInput t ht
  let a := (F t)^672
  let b := (F t)^325730
  let d := (F t)^326402
  have ha : 0≤a := pow_nonneg (F_pos htime.2).le _
  have had : a ≤ d := pow_le_pow_right₀ (one_le_F htime) (by decide : 672 ≤ 326402)
  have hab : a*b=d := (pow_add (F t) 672 325730).symm
  change E t ≤ ε*a*(96 +(16*96768)*(∫ s in 0..t, (F s)^325730) +
    4800*(∫ s in 0..t, (F s)^(-669:ℤ))) at h
  change E t ≤ 1553184*ε*d
  have hinner : 96 +(16*96768)*(∫ s in 0..t, (F s)^325730) +
      4800*(∫ s in 0..t, (F s)^(-669:ℤ)) ≤ 96+(16*96768)*b+4800 := by
    change (∫ s in 0..t,(F s)^325730) ≤ b at hA
    linarith only [hA,hB]
  apply h.trans
  calc _ ≤ (ε*a)*(96+(16*96768)*b+4800) :=
         mul_le_mul_of_nonneg_left hinner (mul_nonneg hε ha)
       _ = (4896*ε)*a + (1548288*ε)*d := by rw [←hab]; ring
       _ ≤ (4896*ε)*d + (1548288*ε)*d := add_le_add_left
         (mul_le_mul_of_nonneg_left had (by positivity)) _
       _ = 1553184*ε*d := by ring

end MajdaGradientBlowup.Proofs.IntegratingFactor

