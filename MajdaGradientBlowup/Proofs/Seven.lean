import MajdaGradientBlowup.Proofs.PaperSP
import MajdaGradientBlowup.Proofs.CompactSets

/-! SP1--SP7 on the same physical solution, at the exact quantifiers of Proposition 6.13.
The finite τ>S witness expresses classical existence past S. -/
noncomputable section
open Set MajdaGradientBlowup
open scoped ContDiff Topology BigOperators
namespace MajdaGradientBlowup.Proofs.PaperRoute

def leading {S : ℝ} (b : FinalConstruction.EnvelopeData S) (ε t x : ℝ) : V :=
  Resonance.profile (b.profile t x) (x/ε) (t/ε)

def physicalGauge (u : MajdaGradientBlowup.Field 3) (t x : ℝ) : V :=
  (Geometry.coeff (Geometry.chartEquiv.symm (u t x))).L.mulVec (deriv (u t) x)

def errorRate (S ε : ℝ) := 1553264*(Tracking.F S)^326402*ε

/-- The equality D_S ε₀(S) = (C_E+C_G)c in (SP5). -/
theorem errorRate_at_threshold {S : ℝ} (hS : S < 1) :
    errorRate S ((1/3106368 : ℝ)*(1-S)^326402) = (1553264/3106368 : ℝ) := by
  have hF : Tracking.F S * (1-S) = 1 := by
    unfold Tracking.F
    exact inv_mul_cancel₀ (sub_pos.mpr hS).ne'
  calc
    _ = (1553264/3106368 : ℝ) * ((Tracking.F S)^326402 * (1-S)^326402) := by
      unfold errorRate
      generalize (Tracking.F S)^326402 = a
      generalize (1-S)^326402 = b
      ring
    _ = _ := by rw [← mul_pow, hF, one_pow, mul_one]

structure SP (S ε τ : ℝ) (u : MajdaGradientBlowup.Field 3) (b : FinalConstruction.EnvelopeData S) : Prop where
  past : S < τ
  pde : C1SolutionOn univ flux (packetDatum ε) u (Ico 0 τ)
  datum_bounds : ContDiff ℝ ∞ (packetDatum ε) ∧ HasCompactSupport (packetDatum ε) ∧
    tsupport (packetDatum ε) ⊆ Icc (-3:ℝ) 3 ∧
    (∀ x, ‖packetDatum ε x‖ ≤ 32*ε) ∧ ∀ x, ‖deriv (packetDatum ε) x‖ ≤ 64
  compact_margin : IsCompact PaperFrozen.K ∧ IsCompact PaperFrozen.Khalf ∧
    PaperFrozen.Khalf ⊆ interior PaperFrozen.K
  range_half : ∀ t ∈ Icc 0 S, ∀ x, u t x ∈ PaperFrozen.Khalf
  support : ∀ t ∈ Icc 0 S, tsupport (u t) ⊆ Icc (-3-t) (3+t)
  tracking : ∀ t ∈ Icc 0 S, ∀ x, ‖physicalGauge u t x - leading b ε t x‖ ≤ errorRate S ε
  tracking_threshold : errorRate S ε ≤ (1553264/3106368 : ℝ) ∧ (1553264/3106368 : ℝ) < 1
  profile_center : ∀ t ∈ Icc 0 S, leading b ε t 0 1 = 32/(1-t)
  profile_bound : ∀ t ∈ Icc 0 S, ∀ x, ‖leading b ε t x‖ ≤ 32/(1-t)
  gradient : ∀ t ∈ Icc 0 S, (32/(1-t)-1)/6 ≤ ⨆ x : ℝ, ‖deriv (u t) x‖ ∧
    (⨆ x : ℝ, ‖deriv (u t) x‖) ≤ 768/(1-t)

theorem packet_SP1_to_SP7 {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402) : SP S ε P.τ (physical P.Y) b := by
  have hτ := past_window P b hS hε hf
  have hcenter (t : ℝ) (ht : t ∈ Icc 0 S) : leading b ε t 0 1 = 32/(1-t) := by
    simp [leading,Resonance.profile,Resonance.mode,Resonance.carrier,Resonance.wave,
      Resonance.frequency,b.center t ht,Tracking.F,div_eq_mul_inv]
  refine ⟨hτ, fromPacketClass P.solution, SingleDatum.SP2_at_threshold hS hε hf,
    ⟨PaperFrozen.K_compact,PaperCompact.paperCompact_isCompact _,StateSets.half_subset_interior⟩,
    fun t ht x ↦ (onWindow P b hS hε hf ht x).1,?_,?_,?_,hcenter,?_,?_⟩
  · intro t ht
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    have hnot : 3+t < |x| := by
      by_contra! h
      exact hn ⟨by linarith only [(abs_le.mp h).1],(abs_le.mp h).2⟩
    exact hx ((onWindow P b hS hε hf ht x).2.2.2.1 hnot)
  · intro t ht x
    have hchart : Geometry.chartEquiv.symm (physical P.Y t x) = P.Y (t,x) :=
      Geometry.chartEquiv.symm_apply_apply _
    change ‖(Geometry.coeff (Geometry.chartEquiv.symm (physical P.Y t x))).L.mulVec _ - _‖ ≤ _
    rw [hchart]
    change ‖gauge P.Y t x - _‖ ≤ _
    rw [← P.pcoord t ⟨ht.1,ht.2.trans_lt hτ⟩ x]
    exact tracking_rate P b hS hε hf ht x
  · refine ⟨?_,by norm_num⟩
    calc
      errorRate S ε ≤ errorRate S ((1/3106368 : ℝ)*(1-S)^326402) :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num)
          (pow_nonneg (Tracking.F_pos hS.2).le _))
      _ = _ := errorRate_at_threshold hS.2
  · intro t ht x
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    change |b.profile t x i * Real.cos _| ≤ _
    rw [abs_mul]
    have hm : Resonance.mass i ≤ 32 := by fin_cases i <;> norm_num [Resonance.mass]
    calc _ ≤ |b.profile t x i| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
         _ ≤ _ := b.bound t ht x i
         _ ≤ 32*Tracking.F t := mul_le_mul_of_nonneg_right hm (Tracking.F_pos (ht.2.trans_lt hS.2)).le
         _ = _ := (div_eq_mul_inv _ _).symm
  · intro t ht
    have hc := center_lower_onWindow P b hS hε hf ht
    have B (x : ℝ) := (onWindow P b hS hε hf ht x).2.2.1
    have hb : BddAbove (range fun x : ℝ ↦ ‖deriv (physical P.Y t) x‖) :=
      ⟨_,by rintro _ ⟨x,rfl⟩; exact B x⟩
    exact ⟨hc.trans (le_ciSup hb 0),ciSup_le B⟩

end MajdaGradientBlowup.Proofs.PaperRoute
