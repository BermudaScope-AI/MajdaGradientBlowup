import MajdaGradientBlowup.Proofs.Quoted69Adapter
import MajdaGradientBlowup.Proofs.Quoted69JetEmbedding
import MajdaGradientBlowup.Proofs.HigherLevel
import MajdaGradientBlowup.Proofs.HigherPaperRoute

/-! Every occurrence of the higher-order local solution in Lemma 6.31 comes
from the same cited Theorem 6.9, applied to the same compactly supported
smooth datum and the same (K). Its trajectory and derivatives are retained
when the Sobolev uniqueness citation is applied on the common window. -/

noncomputable section
open MajdaGradientBlowup Set
open scoped ContDiff

namespace MajdaGradientBlowup.Proofs.PaperRoute

theorem higher_level_from_citations (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder)
    {S ε : ℝ} (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) (k : ℕ) (hk : 3 ≤ k) :
    ∃ P : HigherLocalLevel k S ε, Nonempty (EmbeddedSobolevOrder P.u P.τ k) := by
  obtain ⟨a,b,C,T₁,ha,_,hC,⟨Q⟩⟩ :=
    invoke_quoted69 h69 hε (small_from_packet_threshold hS hf) k (by omega)
  obtain ⟨τ,hτ,hwindow,hfinite,hu,hweak,htime⟩ :=
    quoted69_physical_lifespan (S := S) Q hS.1.le
  obtain ⟨E⟩ := hEmbed Q.u Q.J τ k hτ hk hu.1.continuousOn hweak htime
  let P : HigherLocalLevel k S ε := {
    τ := τ
    τpos := hτ
    u := Q.u
    solution := classical_of_embedding hu (E.toH3 hk)
    localEmbedding := fun t ht ↦ E.slice ht
    jets := Q.J
    weak_on_lifetime := hweak
    time_regular := by
      intro T hT
      have hsub : Icc 0 T ⊆ Ico 0 τ := fun t ht ↦ ⟨ht.1,ht.2.trans_lt hT.2⟩
      exact ⟨fun j hj i ↦ (htime.1 j hj i).mono hsub,
        fun j hj i ↦ (htime.2 j hj i).mono hsub⟩
    integrands := integrands_from_quote Q
      (fun _ ht ↦ hwindow ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩)
    quoted_energy := energy_bounds_from_quote Q hwindow ha hC
    quoted_CT := ct_bound_from_quote Q hfinite
  }
  exact ⟨P, ⟨E⟩⟩

theorem higherLocalInput_from_citations (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder) :
    HigherLocalInput := by
  intro S hS ε hε hf k hk
  obtain ⟨P,_⟩ := higher_level_from_citations h69 hEmbed hS hε hf k hk
  exact ⟨P⟩

/-- The time curve in each finite-order (C_b^n) graph for the *same* order-three
physical solution, on the original closed target interval. -/
def SmoothSpatialTimeData (u : Field 3) (S : ℝ) : Prop :=
  ∀ n : ℕ, ∃ f : ℝ → BoundedSpatialJet n,
    ContDiffOn ℝ 1 f (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, ∀ x, jetProjection 0 (f t) x = u t x

private theorem lowerInput (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder) : LocalInput :=
  localInput_from_quoted69 h69 (embeddingH3_of_embeddingOrder hEmbed)

def selectedFromCitations (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder) :
    SelectedLocalPackets :=
  selectedFromLocal (lowerInput h69 hEmbed)

private def truncateJet {a b : ℕ} (h : a ≤ b) :
    BoundedSpatialJet b →L[ℝ] BoundedSpatialJet a := by
  let L : BoundedSpatialJet b →L[ℝ] (Fin (a+1) → SpatialProfile) :=
    ContinuousLinearMap.pi (fun i : Fin (a+1) ↦ jetProjection ⟨i.val,by omega⟩)
  exact L.codRestrict _ (fun p i x ↦ jetProjection_spatial p
    (j := i.val) (by omega) x)

theorem single_packet_spatial_time_from_citations {S ε : ℝ}
    (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder) (hUnique : QuotedH3Uniqueness)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hf : ε ≤ (1/3106368:ℝ)*(1-S)^326402) :
    SmoothSpatialTimeData (physical P.Y) S := by
  intro n
  obtain ⟨Q,⟨E⟩⟩ := higher_level_from_citations h69 hEmbed hS hε hf (n+3) (by omega)
  have hQ := higher_level_reaches_window P Q hUnique (by omega) b hS hε hf
  have hP := past_window P b hS hε hf
  let L := truncateJet (show n ≤ n+3-2 by omega)
  have hI : Icc 0 S ⊆ Ico 0 Q.τ := fun _ ht ↦ ⟨ht.1,ht.2.trans_lt hQ⟩
  refine ⟨⇑L ∘ E.time, ?_, ?_⟩
  · have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := BoundedSpatialJet (n+3-2)) (F := BoundedSpatialJet n) (n := 1) L
    exact hL.comp_contDiffOn (E.time_c1.mono hI)
  intro t ht x
  change jetProjection 0 (E.time t) x = physical P.Y t x
  rw [E.time_value t (hI ht) x]
  exact congrFun (level_agrees hUnique (by omega) P Q (hI ht) (ht.2.trans_lt hP)) x

end MajdaGradientBlowup.Proofs.PaperRoute
