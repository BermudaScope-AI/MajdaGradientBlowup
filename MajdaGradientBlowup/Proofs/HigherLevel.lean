import MajdaGradientBlowup.Proofs.HigherSelected
import MajdaGradientBlowup.Proofs.Quoted69Uniqueness

/-! §6.6. For every finite differentiation order we use a local solution at that order,
its stated Sobolev energy comparison, and the escape/energy continuation alternative.
At level H³ the cited Sobolev uniqueness identifies the two fields. -/
noncomputable section
open Set Filter MajdaGradientBlowup
open scoped Topology ContDiff BigOperators

namespace MajdaGradientBlowup.Proofs.PaperRoute

/-- Specialized local high-order consequences of the external local Sobolev theorem,
energy inequality and the one-dimensional order-k embedding. The endpoint is not required
to reach S. The estimates on physical range and first derivatives are hypotheses of EE,
not fields supplied for this local solution. No global-in-ε higher bound is included. -/
structure HigherLocalLevel (k : ℕ) (S ε : ℝ) where
  τ : ℝ
  τpos : 0 < τ
  u : Field 3
  solution : MajdaGradientBlowup.Classical univ flux (fun _ ↦ 0) (packetDatum ε) u τ
  localEmbedding : ∀ t ∈ Ico 0 τ, ContDiff ℝ (k-1 : ℕ) (u t)
  jets : SobolevJets.Jets
  weak_on_lifetime : SobolevJets.WeakJetOn u jets k (Ico 0 τ)
  time_regular : ∀ T ∈ Ico 0 τ, SobolevJets.TimeRegularOn jets k (Icc 0 T)
  integrands : SobolevContinuation.RegularEnergyIntegrands u jets k (Ico 0 (min τ S))
  quoted_energy :
    (∀ t ∈ Ico 0 (min τ S), ∀ x, u t x ∈ KS) →
    (∀ t ∈ Ico 0 (min τ S), ∀ x, ‖deriv (u t) x‖ ≤ 768/(1-S) ∧
      ‖derivWithin (fun s ↦ u s x) (Ici 0) t‖ ≤ 768/(1-S)) →
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
      (∀ t ∈ Ico 0 (min τ S), a*SobolevContinuation.sobolevSq jets k t ≤
        SobolevContinuation.symEnergy u jets k t) ∧
      ContinuousOn (SobolevContinuation.symEnergy u jets k) (Ico 0 (min τ S)) ∧
      ∀ t ∈ Ico 0 (min τ S), ∃ d,
        HasDerivWithinAt (SobolevContinuation.symEnergy u jets k) d (Ici t) t ∧
        d ≤ C*(1+1536/(1-S))^2*(1+SobolevContinuation.symEnergy u jets k t)
  quoted_CT :
    τ ≤ S → (∀ t ∈ Ico 0 τ, ∀ x, u t x ∈ KS) →
      ∀ B : ℝ, ∃ t ∈ Ico 0 τ, B < SobolevContinuation.sobolevSq jets k t

def HigherLocalInput : Prop :=
  ∀ S ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ (1/3106368:ℝ)*(1-S)^326402 →
    ∀ k : ℕ, 3≤k → Nonempty (HigherLocalLevel k S ε)

theorem level_agrees {S ε : ℝ} {k : ℕ} (hUnique : QuotedH3Uniqueness) (hk : 3 ≤ k)
    (P : SobolevLocalPacket S ε)
    (Q : HigherLocalLevel k S ε) {t : ℝ} (ht : t ∈ Ico 0 Q.τ) (hP : t < P.τ) :
    Q.u t = physical P.Y t := by
  rcases eq_or_lt_of_le ht.1 with rfl | htPos
  · exact funext fun x ↦ (Q.solution.2.1 x).trans (P.solution.2.1 x).symm
  have hPmem : t ∈ Ico 0 P.τ := ⟨ht.1, hP⟩
  have hQ := lower_order_on ht hk Q.solution Q.weak_on_lifetime (Q.time_regular t ht)
  have hP' := lower_order_on hPmem (le_refl (3 : ℕ)) P.solution
    P.weak_on_lifetime (P.time_regular t hPmem)
  exact funext (hUnique ε t htPos Q.u (physical P.Y) hQ hP' t ⟨ht.1,le_rfl⟩)

theorem higher_level_reaches_window {S ε : ℝ} {k : ℕ} (P : SobolevLocalPacket S ε)
    (Q : HigherLocalLevel k S ε) (hUnique : QuotedH3Uniqueness) (hk : 3 ≤ k)
    (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402) :
    S < Q.τ := by
  have pPast := past_window P b hS he hf
  have hq {t : ℝ} (ht : t ∈ Ico 0 (min Q.τ S)) : t ∈ Ico 0 Q.τ :=
    ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hs {t : ℝ} (ht : t ∈ Ico 0 (min Q.τ S)) : t ∈ Icc 0 S :=
    ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩
  have pRange : ∀ t ∈ Ico 0 (min Q.τ S), ∀ x, Q.u t x ∈ KS := by
    intro t ht x
    rw [level_agrees hUnique hk P Q (hq ht) ((hs ht).2.trans_lt pPast)]
    exact (properEstimates P b hS he hf (hs ht) ((hs ht).2.trans_lt pPast) x).1
  have dx : ∀ t ∈ Ico 0 (min Q.τ S), ∀ x, ‖deriv (Q.u t) x‖ ≤ 768/(1-S) ∧
      ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖ ≤ 768/(1-S) := by
    intro t ht x
    have hp' : t ∈ Ico 0 P.τ := ⟨ht.1,(hs ht).2.trans_lt pPast⟩
    have eqf := level_agrees hUnique hk P Q (hq ht) hp'.2
    have dq := ((Q.solution.2.2.1 t (hq ht) x).2).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    have dp := ((P.solution.2.2.1 t hp' x).2).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    have hp := (properEstimates P b hS he hf (hs ht) hp'.2 x).2.2.1
    have hd := physicalDerivatives P hp' x
    have hF : Tracking.F t ≤ (1-S)⁻¹ := inv_anti₀ (sub_pos.mpr hS.2) (by linarith only [(hs ht).2])
    have h₁ := hd.1
    have h₂ := hd.2
    rw [eqf,dq,eqf,←dp]
    constructor <;> simp only [div_eq_mul_inv] <;> linarith only [h₁,h₂,hp,hF]
  obtain ⟨a,C,ha,hC,comp,cont,est⟩ := Q.quoted_energy pRange dx
  apply SobolevContinuation.cannot_stop_by_S Q.u Q.jets k Q.τpos hS.2 ha hC Q.integrands comp cont est
  intro hs'
  exact Q.quoted_CT hs' (fun t ht x ↦ pRange t (by simpa only [min_eq_left hs'] using ht) x)

theorem selected_smooth_of_higher_local (P : SelectedLocalPackets)
    (hHigh : HigherLocalInput) (hUnique : QuotedH3Uniqueness)
    (n : ℕ) (t : ℝ) (ht : Higher.InTime n t) : ContDiff ℝ ∞ (selectedField P n t) := by
  apply contDiff_infty.mpr
  intro j
  obtain ⟨Q⟩ := hHigh (scale n) ⟨Datum.actual_scale_pos n,Datum.actual_scale_lt_one n⟩
    (freqParam n) (Scales.actual_frequency n).1 (Scales.actual_frequency n).2.le (j+3) (by omega)
  obtain ⟨b⟩ := Envelope.envelopeData_exists (show scale n ∈ Ioo 0 (1:ℝ) from
    ⟨Datum.actual_scale_pos n,Datum.actual_scale_lt_one n⟩)
  have htQ := ht.2.trans_lt (higher_level_reaches_window (P n) Q hUnique (by omega) b
    ⟨Datum.actual_scale_pos n,Datum.actual_scale_lt_one n⟩ (Scales.actual_frequency n).1
    (Scales.actual_frequency n).2.le)
  have htP := ht.2.trans_lt (past_window (P n) b
    ⟨Datum.actual_scale_pos n,Datum.actual_scale_lt_one n⟩ (Scales.actual_frequency n).1
    (Scales.actual_frequency n).2.le)
  change ContDiff ℝ (j:ℕ∞ω) (physical (P n).Y t)
  rw [←level_agrees hUnique (by omega) (P n) Q ⟨ht.1,htQ⟩ htP]
  exact (Q.localEmbedding _ ⟨ht.1,htQ⟩).of_le (Nat.cast_le.mpr (by omega : j ≤ j+3-1))

end MajdaGradientBlowup.Proofs.PaperRoute

