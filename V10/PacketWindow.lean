import V10.PacketTracking
import V10.OriginalSupport
import MajdaLi.PaperCompact


/-! The v10 single-packet estimates and assembly on the manuscript's Sobolev branch.
All the following implications start with local Sobolev data, never a preexisting long-lived
or tracked solution. The external local theory has not been discharged by these implications. -/
noncomputable section
open MajdaLi Set Filter MajdaLi.Compatibility
open scoped Topology ContDiff BoundedContinuousFunction

namespace V10.PaperRoute

/-- The input still owed to the quoted local Sobolev theory, for each fixed datum. -/
def LocalInput : Prop :=
  ∀ S ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ (1/3106368:ℝ)*(1-S)^326402 →
    Nonempty (SobolevLocalPacket S ε)

private theorem collectRate (x z : ℝ) : 1553184*x*z + 80*x*z = (1553264*z)*x := by ring

private theorem tracking_rate_at_point {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Ico 0 (min S P.τ)) (x : ℝ) :
    ‖P.p t x - Resonance.profile (b.profile t x) (x/ε) (t/ε)‖ ≤
      (1553264 * (Tracking.F S)^326402)*ε := by
  have htS : t ≤ S := ht.2.le.trans (min_le_left _ _)
  have hav : t < P.τ := ht.2.trans_le (min_le_right _ _)
  have he := (properEstimates P b hS hε hf ⟨ht.1,htS⟩ hav x).2.2.2
  have hm : Tracking.F t ≤ Tracking.F S := inv_anti₀ (sub_pos.mpr hS.2) (sub_le_sub_left htS 1)
  have htpos := (Tracking.F_pos (htS.trans_lt hS.2)).le
  have hs1 := Tracking.one_le_F (show S ∈ Ico (0:ℝ) 1 from ⟨hS.1.le,hS.2⟩)
  have h₁ := pow_le_pow_left₀ htpos hm 326402
  have h₂ := (pow_le_pow_left₀ htpos hm 2).trans
    (pow_le_pow_right₀ hs1 (show 2 ≤ 326402 by decide))
  calc
    _ ≤ _ := he
    _ ≤ 1553184*ε*(Tracking.F S)^326402 + 80*ε*(Tracking.F S)^326402 :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := collectRate _ _


/-- Equation (98) in the spatial supremum norm on its half-open interval. -/
theorem tracking_rate_before_endpoint {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Ico 0 (min S P.τ)) :
    ‖P.p t - Profiles.leadingSup b.profile ε t‖ ≤ (1553264 * (Tracking.F S)^326402)*ε := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  change ‖P.p t x - Profiles.leadingSup b.profile ε t x‖ ≤ _
  rw [Profiles.leadingSup_eval]
  exact tracking_rate_at_point P b hS hε hf ht x

/-- After SP1, close the half-open tracking bound using continuity of the spatial supremum norm. -/
theorem tracking_rate {S ε : ℝ} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    ‖P.p t x - Resonance.profile (b.profile t x) (x/ε) (t/ε)‖ ≤
      (1553264 * (Tracking.F S)^326402)*ε := by
  let err := fun s : ℝ ↦ P.p s - Profiles.leadingSup b.profile ε s
  let rate := (1553264 * (Tracking.F S)^326402)*ε
  have hbefore (s : ℝ) (hs : s ∈ Ico 0 (min S P.τ)) : ‖err s‖ ≤ rate :=
    tracking_rate_before_endpoint P b hS hε hf hs
  have hτ := past_window P b hS hε hf
  have hsub : Icc 0 S ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hτ⟩
  have hcl : closure (Ico (0:ℝ) S) = Icc 0 S := closure_Ico hS.1.ne
  have hc : ContinuousOn (fun s ↦ ‖err s‖) (Icc 0 S) :=
    ((P.cp.mono hsub).sub (Profiles.leadingSup_cont b.continuous ε)).norm
  have he : ‖err t‖ ≤ rate := le_on_closure (s := Ico (0:ℝ) S)
    (fun s hs ↦ hbefore s ⟨hs.1,lt_min hs.2 (hs.2.trans hτ)⟩)
    (by simpa only [hcl] using hc) continuousOn_const (by simpa only [hcl] using ht)
  have hx := ((err t).norm_coe_le_norm x).trans he
  change ‖P.p t x - Profiles.leadingSup b.profile ε t x‖ ≤ rate at hx
  rw [Profiles.leadingSup_eval] at hx
  exact hx

private theorem errorRate_le_one {S ε : ℝ} (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) :
    (1553264 * (Tracking.F S)^326402)*ε ≤ 1 := by
  have hsmall := Tracking.threshold_power (n := 326402)
    (right_mem_Icc.mpr hS.1.le) hS.2 hε.le hf le_rfl
  calc
    _ = 1553264*(ε*(Tracking.F S)^326402) := by ring
    _ ≤ 1553264*(1/3106368 : ℝ) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ ≤ 1 := by norm_num

/-- The upper spatial-gradient bound in (100), with continuity used only after SP1. -/
theorem spatial_norm_upper_onWindow {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖P.spatialDerivative t‖ ≤ 768/(1-t) := by
  have hbefore (s : ℝ) (hs : s ∈ Ico 0 (min S P.τ)) : ‖P.spatialDerivative s‖ ≤ 768/(1-s) := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    have hsS : s ∈ Icc 0 S := ⟨hs.1,hs.2.le.trans (min_le_left _ _)⟩
    have hsτ : s ∈ Ico 0 P.τ := ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩
    have hp := (properEstimates P b hS hε hf hsS hsτ.2 x).2.2.1
    have hd := (physicalDerivatives P hsτ x).1
    rw [P.spatialDerivative_eval s hsτ x]
    simp only [Tracking.F,div_eq_mul_inv] at hp ⊢
    linarith only [hp,hd]
  have hτ := past_window P b hS hε hf
  have hsub : Icc 0 S ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hτ⟩
  have hcl : closure (Ico (0:ℝ) S) = Icc 0 S := closure_Ico hS.1.ne
  have hF : ContinuousOn (fun s ↦ 768/(1-s)) (Icc 0 S) := by
    simpa only [Tracking.F,div_eq_mul_inv] using
      (Tracking.F_continuousOn hS.2).const_mul (768 : ℝ)
  exact le_on_closure (s := Ico (0:ℝ) S)
    (fun s hs ↦ hbefore s ⟨hs.1,lt_min hs.2 (hs.2.trans hτ)⟩)
    (by simpa only [hcl] using (P.spatialDerivative_continuous.mono hsub).norm)
    (by simpa only [hcl] using hF) (by simpa only [hcl] using ht)

/-- The central-point lower bound of SP7, first before the endpoint and then by continuity. -/
theorem center_lower_onWindow {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    (32/(1-t)-1)/6 ≤ ‖deriv (physical P.Y t) 0‖ := by
  let lower := fun s : ℝ ↦ (32/(1-s)-1)/6
  have hbefore (s : ℝ) (hs : s ∈ Ico 0 (min S P.τ)) :
      lower s ≤ ‖P.spatialDerivative s 0‖ := by
    have hsS : s ∈ Icc 0 S := ⟨hs.1,hs.2.le.trans (min_le_left _ _)⟩
    have hsτ : s ∈ Ico 0 P.τ := ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩
    have hrate := tracking_rate_before_endpoint P b hS hε hf hs
    have he := ((P.p s - Profiles.leadingSup b.profile ε s).norm_coe_le_norm 0).trans
      (hrate.trans (errorRate_le_one hS hε hf))
    change ‖P.p s 0 - Profiles.leadingSup b.profile ε s 0‖ ≤ 1 at he
    rw [Profiles.leadingSup_eval] at he
    have hi := (norm_le_pi_norm (P.p s 0 - Resonance.profile (b.profile s 0) (0/ε) (s/ε))
      (1:Fin 3)).trans he
    have hcenter : Resonance.profile (b.profile s 0) (0/ε) (s/ε) 1 = 32*Tracking.F s := by
      simp [Resonance.profile,Resonance.mode,Resonance.carrier,Resonance.wave,
        Resonance.frequency,b.center s hsS]
    change |P.p s 0 1 - Resonance.profile _ _ _ 1| ≤ 1 at hi
    rw [hcenter] at hi
    have hrow := norm_le_pi_norm (P.p s 0) (1:Fin 3)
    have hu := Bounds.left_bound (P.Y (s,0)) (deriv (physical P.Y s) 0)
    change ‖gauge P.Y s 0‖ ≤ 6*‖deriv (physical P.Y s) 0‖ at hu
    rw [← P.pcoord s hsτ 0,← P.spatialDerivative_eval s hsτ 0] at hu
    change |P.p s 0 1| ≤ ‖P.p s 0‖ at hrow
    simp only [lower,div_eq_mul_inv,Tracking.F] at hi ⊢
    linarith only [hrow,hu,(abs_le.mp hi).1,le_abs_self (P.p s 0 1)]
  have hτ := past_window P b hS hε hf
  have hsub : Icc 0 S ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hτ⟩
  have hcl : closure (Ico (0:ℝ) S) = Icc 0 S := closure_Ico hS.1.ne
  have hleft : ContinuousOn lower (Icc 0 S) := by
    have hF : ContinuousOn (fun s ↦ (32 : ℝ) * Tracking.F s) (Icc 0 S) :=
      continuousOn_const.mul (Tracking.F_continuousOn hS.2)
    have hOne : ContinuousOn (fun _ : ℝ ↦ (1:ℝ)) (Icc 0 S) := continuousOn_const
    simpa only [lower,Tracking.F,div_eq_mul_inv,Pi.sub_apply] using (hF.sub hOne).div_const (6:ℝ)
  have hright : ContinuousOn (fun s ↦ ‖P.spatialDerivative s 0‖) (Icc 0 S) :=
    ((BoundedContinuousFunction.lipschitz_eval_const (0:ℝ)).continuous.comp_continuousOn
      (P.spatialDerivative_continuous.mono hsub)).norm
  have h : lower t ≤ ‖P.spatialDerivative t 0‖ := le_on_closure (s := Ico (0:ℝ) S)
    (fun s hs ↦ hbefore s ⟨hs.1,lt_min hs.2 (hs.2.trans hτ)⟩)
    (by simpa only [hcl] using hleft) (by simpa only [hcl] using hright)
    (by simpa only [hcl] using ht)
  rw [P.spatialDerivative_eval t (hsub ht) 0] at h
  exact h

theorem onWindow {S ε : ℝ} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    physical P.Y t x ∈ KS ∧ ‖physical P.Y t x‖ ≤ 2 ∧
      ‖deriv (physical P.Y t) x‖ ≤ 768/(1-t) ∧ (3+t < |x| → physical P.Y t x = 0) ∧
      ‖P.p t x - Resonance.profile (b.profile t x) (x/ε) (t/ε)‖ ≤ 1 := by
  have hτ := past_window P b hS hε hf
  have hsub : Icc 0 S ⊆ Ico 0 P.τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt hτ⟩
  have hcl : closure (Ico (0:ℝ) S) = Icc 0 S := closure_Ico hS.1.ne
  have htcl : t ∈ closure (Ico 0 S) := by simpa only [hcl] using ht
  have hopen (s : ℝ) (hs : s ∈ Ico 0 S) :=
    properEstimates P b hS hε hf ⟨hs.1,hs.2.le⟩ (hs.2.trans hτ) x
  have hU : ContinuousOn (fun s ↦ physical P.Y s x) (Icc 0 S) :=
    P.solution.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ ⟨hsub hs,trivial⟩)
  have hKS : IsClosed KS := (PaperCompact.paperCompact_isCompact (3/40 : ℝ)).isClosed
  have hKopen : MapsTo (fun s ↦ physical P.Y s x) (Ico 0 S) KS :=
    fun s hs ↦ (hopen s hs).1
  have hK : physical P.Y t x ∈ KS := by
    have hclosed := hKopen.closure_of_continuousOn (by simpa only [hcl] using hU)
    simpa only [hKS.closure_eq] using hclosed htcl
  have hu : ‖physical P.Y t x‖ ≤ 2 := le_on_closure (s := Ico (0:ℝ) S)
    (fun s hs ↦ (hopen s hs).2.1)
    (by simpa only [hcl] using hU.norm) continuousOn_const htcl
  refine ⟨hK,hu,?_,OriginalSupport.support_of_physical P b hS hε hf ht (hsub ht).2,?_⟩
  · have hx := (P.spatialDerivative t).norm_coe_le_norm x
    rw [P.spatialDerivative_eval t (hsub ht) x] at hx
    exact hx.trans (spatial_norm_upper_onWindow P b hS hε hf ht)
  · exact (tracking_rate P b hS hε hf ht x).trans (errorRate_le_one hS hε hf)

end V10.PaperRoute
