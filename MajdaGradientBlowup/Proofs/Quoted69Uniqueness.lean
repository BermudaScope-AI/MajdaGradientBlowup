import MajdaGradientBlowup.Proofs.Statement
import MajdaGradientBlowup.Proofs.SobolevJets
import MajdaGradientBlowup.Proofs.ConePaperRoute

/-! The uniqueness assertion at level H³ cited in the proof of smoothness of a
single packet. The two solutions must both lie in the actual time-dependent
Sobolev class used in Theorem 6.9. -/

noncomputable section
open Set MajdaGradientBlowup

namespace MajdaGradientBlowup.Proofs.PaperRoute

def SobolevCauchyOn (k : ℕ) (ε : ℝ) (u : Field 3) (I : Set ℝ) : Prop :=
  C1SolutionOn univ flux (packetDatum ε) u I ∧
    ∃ J, SobolevJets.WeakJetOn u J k I ∧ SobolevJets.TimeRegularOn J k I

def QuotedH3Uniqueness : Prop :=
  ∀ (ε T : ℝ), 0 < T → ∀ (u v : Field 3),
    SobolevCauchyOn 3 ε u (Icc 0 T) →
    SobolevCauchyOn 3 ε v (Icc 0 T) →
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x

/-- The constructed flux satisfies Lemma 2.5 of the paper. Its classical
uniqueness applies in particular to the two H³ solutions on the common strip. -/
theorem h3_uniqueness_for_packet : QuotedH3Uniqueness := by
  intro ε T hT u v hu hv
  exact MajdaGradientBlowup.Proofs.ConeEnergy.physical_unique_via_lemma25 hT hu.1 hv.1

/-- Restriction to a common time interval and to the lower Sobolev order. -/
theorem lower_order_on {ε τ T : ℝ} {k l : ℕ} {u : Field 3} {J : SobolevJets.Jets}
    (hT : T ∈ Ico 0 τ) (hl : l ≤ k)
    (hsol : MajdaGradientBlowup.Classical univ flux (fun _ ↦ 0) (packetDatum ε) u τ)
    (hJ : SobolevJets.WeakJetOn u J k (Ico 0 τ))
    (htime : SobolevJets.TimeRegularOn J k (Icc 0 T)) :
    SobolevCauchyOn l ε u (Icc 0 T) := by
  have hsub : Icc 0 T ⊆ Ico 0 τ := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hT.2⟩
  refine ⟨(MajdaGradientBlowup.Proofs.fromPacketClass hsol).restrict hsub, J, ?_, ?_⟩
  · refine ⟨fun t ht x ↦ hJ.1 t (hsub ht) x, ?_, ?_⟩
    · exact fun t ht j hj i ↦ hJ.2.1 t (hsub ht) j (hj.trans hl) i
    · exact fun t ht j hj ↦ hJ.2.2 t (hsub ht) j (hj.trans_le hl)
  · exact ⟨fun j hj ↦ htime.1 j (hj.trans hl),
      fun j hj ↦ htime.2 j (hj.trans_le hl)⟩

end MajdaGradientBlowup.Proofs.PaperRoute
