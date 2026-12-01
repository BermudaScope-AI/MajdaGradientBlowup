import V10.PacketTracking
import V10.ExteriorSup
import V10.IntegralGronwall

/-! Paper v10's exterior supremum support proof, SP4, TeX lines 3117–3164. -/
noncomputable section
open MajdaLi Set Filter MeasureTheory MajdaLi.Compatibility
open scoped Topology BoundedContinuousFunction ContDiff
namespace V10.PaperRoute.OriginalSupport

theorem R72 (i : Fin 3) {t x s : ℝ}
    (hx : 3+t < |x|) (hs : s ≤ t) :
    3+s < |(x-speeds i*t)+speeds i*s| := by
  have hspeed : |speeds i| ≤ 1 := by fin_cases i <;> norm_num [speeds]
  have hdist : |x-((x-speeds i*t)+speeds i*s)| ≤ t-s := by
    have e : x-((x-speeds i*t)+speeds i*s) = speeds i*(t-s) := by ring
    rw [e,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hspeed (sub_nonneg.mpr hs)
  have htri := abs_add_le (x-((x-speeds i*t)+speeds i*s)) ((x-speeds i*t)+speeds i*s)
  rw [sub_add_cancel] at htri
  linarith

theorem initial_projected_zero {S ε : ℝ} (P : SobolevLocalPacket S ε)
    {x : ℝ} (hx : 3 < |x|) : P.p 0 x = 0 :=
  (initial_p P x).trans (PacketInitial.initial_zero_outside ε x hx).2.1


/-- v10 SP4 Step 1 on the whole positive/negative exterior. -/
theorem m_initial_zero {S ε : ℝ} (P : SobolevLocalPacket S ε) :
    ExteriorSup.m P.p 0 = 0 := by
  apply le_antisymm _ (ExteriorSup.nonneg P.p 0)
  apply csSup_le
  · exact ⟨‖P.p 0 4‖,4,by norm_num [ExteriorSup.outside],rfl⟩
  · rintro y ⟨x,hx,rfl⟩
    have h : 3 < |x| := by simpa [ExteriorSup.outside] using hx
    simp [initial_projected_zero P h]

/-- Backward characteristic through (t,x) as in R72. -/
def position (i : Fin 3) (t x s : ℝ) : ℝ := (x-speeds i*t)+speeds i*s

theorem position_eq (i : Fin 3) (t x s : ℝ) :
    position i t x s = x - speeds i * (t-s) := by unfold position; ring

/-- v10 SP4 Step 3, signed integral identity for the *actual* characteristic gradient. -/
theorem duhamel {S ε : ℝ} (P : SobolevLocalPacket S ε)
    {t x : ℝ} (ht : t ∈ Ico 0 P.τ) (hx : 3+t < |x|) (i : Fin 3) :
    P.p t x i = ∫ s in 0..t, coefficient (P.Y (s, position i t x s)) i *
      Resonance.quadratic (P.p s (position i t x s)) := by
  let x₀ := x-speeds i*t
  let q := fun s : ℝ ↦ (s,x₀+speeds i*s)
  have hsub : Icc 0 t ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hq : Continuous q := by dsimp [q]; fun_prop
  have htq : MapsTo q (Icc 0 t) (Window P.τ) := fun s hs ↦ ⟨hsub hs,trivial⟩
  have hp : ContinuousOn (fun s ↦ P.p s (q s).2) (Icc 0 t) :=
    continuous_eval.comp_continuousOn ((P.cp.mono hsub).prodMk (continuous_snd.comp hq).continuousOn)
  have hY : ContinuousOn (fun s ↦ P.Y (q s)) (Icc 0 t) := by
    have hu := P.solution.1.continuousOn.comp hq.continuousOn htq
    apply (Geometry.inverse_analytic.continuous.comp_continuousOn hu).congr
    intro s hs
    exact (Geometry.chartEquiv.symm_apply_apply _).symm
  let f := fun s ↦ coefficient (P.Y (q s)) i * Resonance.quadratic (P.p s (q s).2)
  have hf : ContinuousOn f (Icc 0 t) := by
    apply ((Drivers.coefficient_smooth i).continuous.comp_continuousOn hY).mul
    exact (by unfold Resonance.quadratic; fun_prop :
      Continuous (fun p : V ↦ Resonance.quadratic p)).comp_continuousOn hp
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r ↦ P.p r (q r).2 i) (f s) s := by
    have hdom : q s ∈ domain P.τ := ⟨⟨hs.1,hs.2.trans ht.2⟩,trivial⟩
    exact CharacteristicEstimates.p_trace_deriv P.Y (fun z ↦ P.p z.1 z.2) i x₀ s
      (diff_p P hdom i) (equations P hdom).2
  have D := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((continuous_apply i).comp_continuousOn hp) hder (hf.intervalIntegrable_of_Icc ht.1)
  have h0out : 3 < |(q 0).2| := by
    simpa only [add_zero] using R72 i hx ht.1
  have hqt : (q t).2 = x := by dsimp [q,x₀]; ring
  change (∫ s in 0..t, f s) = P.p t (q t).2 i - P.p 0 (q 0).2 i at D
  rw [initial_projected_zero P h0out, Pi.zero_apply, sub_zero, hqt] at D
  exact D.symm

private theorem exterior_characteristic_bound {S ε : ℝ} (P : SobolevLocalPacket S ε)
    {t x : ℝ} (ht : t ∈ Ico 0 P.τ) (hx : 3+t < |x|)
    (hmajorant : IntervalIntegrable (fun s ↦ 6*‖P.p s‖*ExteriorSup.m P.p s) volume 0 t)
    (i : Fin 3) :
    |P.p t x i| ≤ ∫ s in 0..t, 6*‖P.p s‖*ExteriorSup.m P.p s := by
  let x₀ := x-speeds i*t
  let q := fun s : ℝ ↦ (s,x₀+speeds i*s)
  have hsub : Icc 0 t ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hq : Continuous q := by dsimp [q]; fun_prop
  have htq : MapsTo q (Icc 0 t) (Window P.τ) := fun s hs ↦ ⟨hsub hs,trivial⟩
  have hp : ContinuousOn (fun s ↦ P.p s (q s).2) (Icc 0 t) :=
    continuous_eval.comp_continuousOn ((P.cp.mono hsub).prodMk (continuous_snd.comp hq).continuousOn)
  have hY : ContinuousOn (fun s ↦ P.Y (q s)) (Icc 0 t) := by
    have hu := P.solution.1.continuousOn.comp hq.continuousOn htq
    apply (Geometry.inverse_analytic.continuous.comp_continuousOn hu).congr
    intro s hs
    exact (Geometry.chartEquiv.symm_apply_apply _).symm
  let f := fun s ↦ coefficient (P.Y (q s)) i * Resonance.quadratic (P.p s (q s).2)
  have hf : ContinuousOn f (Icc 0 t) := by
    apply ((Drivers.coefficient_smooth i).continuous.comp_continuousOn hY).mul
    exact (by unfold Resonance.quadratic; fun_prop :
      Continuous (fun p : V ↦ Resonance.quadratic p)).comp_continuousOn hp
  have D := duhamel P ht hx i
  change P.p t x i = ∫ s in 0..t, f s at D
  rw [D, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply intervalIntegral.integral_mono_on ht.1 (hf.norm.intervalIntegrable_of_Icc ht.1) hmajorant
  intro s hs
  let m := ExteriorSup.m P.p s
  have hm : 0 ≤ m := ExteriorSup.nonneg P.p s
  have hpoint : ‖P.p s (q s).2‖ ≤ m :=
    ExteriorSup.value_le P.p (R72 i hx hs.2)
  have hφ := Resonance.quadratic_difference (P.p s (q s).2) 0 m 0 m
    (fun j ↦ (norm_le_pi_norm _ j).trans hpoint)
    (fun _ ↦ by simp)
    (fun j ↦ by simpa using (norm_le_pi_norm (P.p s (q s).2) j).trans hpoint)
  simp only [Resonance.quadratic, Pi.zero_apply, mul_zero, add_zero, sub_zero] at hφ
  change ‖coefficient (P.Y (q s)) i * Resonance.quadratic (P.p s (q s).2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  apply (mul_le_mul_of_nonneg_right (Bounds.coefficient_abs (P.Y (q s)) i) (abs_nonneg _)).trans
  rw [one_mul]
  apply hφ.trans
  have hb := ExteriorSup.le_full_norm P.p s
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤6)) hm


/-- v10 R73, with the coefficient 6 outside the integral exactly as printed. -/
theorem R73 {S ε : ℝ} (P : SobolevLocalPacket S ε) {t : ℝ} (ht : t ∈ Ico 0 P.τ)
    (hi : IntervalIntegrable (fun s ↦ 6*‖P.p s‖*ExteriorSup.m P.p s) volume 0 t) :
    ExteriorSup.m P.p t ≤ 6 * ∫ s in 0..t, ‖P.p s‖*ExteriorSup.m P.p s := by
  rw [←intervalIntegral.integral_const_mul]
  simp_rw [←mul_assoc (6:ℝ)]
  apply csSup_le
  · refine ⟨‖P.p t (|3+t|+1)‖,|3+t|+1,?_,rfl⟩
    change 3+t < abs (|3+t|+1)
    rw [abs_of_nonneg (by positivity)]
    linarith only [le_abs_self (3+t)]
  · rintro _ ⟨x,hx,rfl⟩
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    exact exterior_characteristic_bound P ht hx hi i

theorem exterior_gradient_zero {S ε : ℝ} (P : SobolevLocalPacket S ε)
    {T C : ℝ} (hT : T ∈ Ico 0 P.τ) (hC : 0 ≤ C)
    (hP : ∀ t ∈ Icc 0 T, ‖P.p t‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ∀ x, 3+t < |x| → P.p t x = 0 := by
  have hs : Icc 0 T ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hT.2⟩
  have cp := P.cp.mono hs
  have hm := ExteriorSup.integrable_on_window hT.1 cp hP
  have hweighted : IntervalIntegrable (fun s ↦ 6*‖P.p s‖*ExteriorSup.m P.p s) volume 0 T := by
    have h6 (s : ℝ) (hs : s ∈ Icc 0 T) :
        ContinuousWithinAt (fun r : ℝ ↦ 6*‖P.p r‖) (Icc 0 T) s :=
      continuousWithinAt_const.mul (cp.norm s hs)
    have h := hm.mul_continuousOn (g := fun s ↦ 6*‖P.p s‖)
      (by rw [uIcc_of_le hT.1]; exact h6)
    simpa only [mul_comm] using h
  have volterra (t : ℝ) (ht : t ∈ Icc 0 T) :
      ExteriorSup.m P.p t ≤ ∫ s in 0..t, 6*‖P.p s‖*ExteriorSup.m P.p s := by
    have hminor := hweighted.mono_set (c := 0) (d := t) (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.1]
      exact Icc_subset_Icc_right ht.2)
    rw [show (fun s ↦ 6*‖P.p s‖*ExteriorSup.m P.p s) =
        (fun s ↦ 6*(‖P.p s‖*ExteriorSup.m P.p s)) by funext s; ring,
      intervalIntegral.integral_const_mul]
    exact V10.PaperRoute.OriginalSupport.R73 P (hs ht) hminor
  have hgr (t : ℝ) (ht : t ∈ Icc 0 T) :
      ExteriorSup.m P.p t ≤ (6*C)*(∫ s in 0..t, ExteriorSup.m P.p s) := by
    rcases ht.1.eq_or_lt with h0 | _
    · subst t
      simp [m_initial_zero P]
    have hminor : IntervalIntegrable (ExteriorSup.m P.p) volume 0 t := hm.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.1]
      exact Icc_subset_Icc_right ht.2)
    have hweighted' : IntervalIntegrable (fun s ↦ 6*‖P.p s‖*ExteriorSup.m P.p s)
        volume 0 t := hweighted.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.1]
      exact Icc_subset_Icc_right ht.2)
    apply (volterra t ht).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 hweighted' (hminor.const_mul _)
    intro s hst
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hP s ⟨hst.1,hst.2.trans ht.2⟩) (by norm_num))
      (ExteriorSup.nonneg P.p s)
  have hzero := zero_of_integral_gronwall hT.1 (mul_nonneg (by norm_num) hC) hm
    (fun t _ ↦ ExteriorSup.nonneg P.p t) hgr
  intro t ht x hx
  apply norm_le_zero_iff.mp
  simpa only [hzero t ht] using ExteriorSup.value_le P.p hx

theorem support_before_endpoint {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1)
    (hε : 0 < ε) (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402)
    {T X : ℝ} (ht : T ∈ Ico 0 S) (hTp : T < P.τ)
    (hout : 3+T < |X|) : physical P.Y T X = 0 := by
  have hP (t : ℝ) (hs : t ∈ Icc 0 T) : ‖P.p t‖ ≤ 64*Tracking.F S := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    have hsS : t ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2.le⟩
    have hb := (properEstimates P b hS hε hf hsS (hs.2.trans_lt hTp) x).2.2.1
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact inv_anti₀ (sub_pos.mpr hS.2) (sub_le_sub_left hsS.2 _)
  have hzero := exterior_gradient_zero P ⟨ht.1,hTp⟩
    (mul_nonneg (by norm_num) (Tracking.F_pos hS.2).le) hP
  let u := fun s ↦ P.Y (s,X)
  have hsub : Icc 0 T ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hTp⟩
  have hy : ContinuousOn u (Icc 0 T) := by
    have hmap : MapsTo (fun s : ℝ ↦ (s,X)) (Icc 0 T) (Window P.τ) :=
      fun s hs ↦ ⟨hsub hs,trivial⟩
    have hf : Continuous (fun s : ℝ ↦ (s,X)) := by fun_prop
    have hu := P.solution.1.continuousOn.comp hf.continuousOn hmap
    exact (Geometry.inverse_analytic.continuous.comp_continuousOn hu).congr
      (fun _ _ ↦ (Geometry.chartEquiv.symm_apply_apply _).symm)
  have h₀ : u 0 = 0 := by
    apply Geometry.chart_bijective.injective
    change physical P.Y 0 X = Geometry.chart 0
    rw [P.solution.2.1 X,← PacketInitial.physical_initial]
    exact congrArg Geometry.chart (PacketInitial.initial_zero_outside ε X (by linarith only [hout,ht.1])).1
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt u 0 s := by
    have hdom : (s,X) ∈ domain P.τ := ⟨⟨hs.1,hs.2.trans hTp⟩,trivial⟩
    have hc : HasDerivAt (fun r : ℝ ↦ (r,X)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s X)
    have hy' := ((P.twice (s,X) hdom).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hdom)).differentiableAt (by norm_num)
    have hd := hy'.hasFDerivAt.comp_hasDerivAt s hc
    change HasDerivAt u (dt P.Y (s,X)) s at hd
    rw [(equations P hdom).1] at hd
    change HasDerivAt u (-((Geometry.coeff (P.Y (s,X))).Rhat.mulVec
      (Geometry.Coeff.speeds.mulVec (P.p s X)))) s at hd
    rw [hzero s ⟨hs.1.le,hs.2.le⟩ X (by linarith only [hout,hs.2])] at hd
    simpa using hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hy hder
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0:V)) volume 0 T)
  have hU : u T = 0 := by simpa [h₀] using h.symm
  change Geometry.chart (u T) = 0
  rw [hU]
  ext i
  fin_cases i <;> simp [Geometry.chart, Geometry.H, Geometry.P]

/-- SP4 first holds on each open target window. At its closed endpoint, v10
passes to the limit using continuity after SP1 has given S < τ. -/
theorem support_of_physical {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1)
    (hε : 0 < ε) (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402)
    {T X : ℝ} (ht : T ∈ Icc 0 S) (hTp : T < P.τ)
    (hout : 3+T < |X|) : physical P.Y T X = 0 := by
  rcases lt_or_eq_of_le ht.2 with hbefore | heq
  · exact support_before_endpoint P b hS hε hf ⟨ht.1,hbefore⟩ hTp hout
  · subst T
    have hsub : Icc 0 S ⊆ Ico 0 P.τ := fun t h ↦ ⟨h.1,h.2.trans_lt hTp⟩
    have hc : ContinuousOn (fun t ↦ physical P.Y t X) (Icc 0 S) :=
      P.solution.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t h ↦ ⟨hsub h,trivial⟩)
    have he : EqOn (fun t ↦ physical P.Y t X) (fun _ ↦ 0) (Ico 0 S) := by
      intro t ht
      exact support_before_endpoint P b hS hε hf ht (ht.2.trans hTp)
        (by linarith only [hout,ht.2])
    exact he.of_subset_closure hc continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hS.1.ne]) (right_mem_Icc.mpr hS.1.le)

end V10.PaperRoute.OriginalSupport
