import MajdaGradientBlowup.Proofs.PacketWindow
import MajdaGradientBlowup.Proofs.MainResult
import MajdaGradientBlowup.Proofs.SingleDatum

noncomputable section
open MajdaGradientBlowup Set Filter MajdaGradientBlowup.Compatibility
open scoped Topology ContDiff

namespace MajdaGradientBlowup.Proofs.PaperRoute

private theorem member_estimates {S ε : ℝ} (P : SobolevLocalPacket S ε)
    (b : FinalConstruction.EnvelopeData S) (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) :
    ∀ t ∈ Icc 0 S, (32/(1-t)-1)/6 ≤ ‖deriv (physical P.Y t) 0‖ ∧
      ∀ x, ‖physical P.Y t x‖ ≤ 2 ∧ ‖deriv (physical P.Y t) x‖ ≤ 768/(1-t) ∧
        (3+t < |x| → physical P.Y t x = 0) := by
  intro t ht
  refine ⟨center_lower_onWindow P b hS hε hf ht, fun x ↦ ?_⟩
  obtain ⟨_,hu,hx,hs,_⟩ := onWindow P b hS hε hf ht x
  exact ⟨hu,hx,hs⟩

/-- A single use of the local-input family supplies every exact packet needed for gluing. -/
theorem packets_from_local (localInput : LocalInput) : FinalConstruction.ExactSinglePackets := by
  intro S hS ε hε hf
  obtain ⟨P⟩ := localInput S hS ε hε hf
  obtain ⟨b⟩ := Envelope.envelopeData_exists hS
  exact ⟨P.τ, physical P.Y, past_window P b hS hε hf, P.solution,
    member_estimates P b hS hε hf, fun t ht x ↦ (onWindow P b hS hε hf ht x).1⟩

/-- This is the same choice of Sobolev solution in the construction and in
the later regularity proof. -/
def chosenLocalPacket (h : LocalInput) (n : ℕ) : SobolevLocalPacket (scale n) (freqParam n) :=
  Classical.choice (h (scale n) ⟨Datum.actual_scale_pos n, Datum.actual_scale_lt_one n⟩
    (freqParam n) (Scales.actual_frequency n).1 (Scales.actual_frequency n).2.le)

def assemblyPacket (h : LocalInput) (n : ℕ) : PaperCompact.Packet n := by
  let P := chosenLocalPacket h n
  have hS : scale n ∈ Ioo (0:ℝ) 1 := ⟨Datum.actual_scale_pos n, Datum.actual_scale_lt_one n⟩
  let b := Classical.choice (Envelope.envelopeData_exists hS)
  have he := Scales.actual_frequency n
  exact ⟨P.τ,physical P.Y,past_window P b hS he.1 he.2.le,P.solution,
    member_estimates P b hS he.1 he.2.le,
    fun t ht x ↦ (onWindow P b hS he.1 he.2.le ht x).1⟩

def packedFromLocal (h : LocalInput) : Field 3 := PaperCompact.glued (assemblyPacket h)

/-- The proved gluing, with all original parameters, consumes the exact physical packets
certified by the Sobolev-branch argument above. -/
theorem packed_witness_from_local (localInput : LocalInput) :
    let u := packedFromLocal localInput
    C1SolutionOn univ flux datum u (Ico 0 1) ∧
      ProperStripBounds u 1 ∧ (∀ t ∈ Ico 0 1, ∀ x, u t x ∈ PaperFrozen.K) ∧
      DivergenceAt u 1 ∧ (∀ t ∈ Ico 0 1, (32/(1-t)-1)/6 ≤ ⨆ x : ℝ, ‖deriv (u t) x‖ ∧
        (⨆ x : ℝ, ‖deriv (u t) x‖) ≤ 768/(1-t)) := by
  let u := packedFromLocal localInput
  obtain ⟨hcl,_,hK,hi,lo⟩ := PaperCompact.glued_in_exact_compact (assemblyPacket localInput)
  have limU := gradient_norm_limit hi lo
  have hrange (t : ℝ) (ht : t ∈ Ico 0 1) (x : ℝ) : u t x ∈ PaperFrozen.K :=
    PaperFrozen.Khalf_subset (hK t ht x)
  obtain ⟨z,_,hmax⟩ := PaperFrozen.K_compact.exists_isMaxOn
    ⟨u 0 0,hrange 0 ⟨le_rfl,zero_lt_one⟩ 0⟩ (f := fun v : V ↦ ‖v‖)
      continuous_norm.continuousOn
  refine ⟨fromPacketClass hcl,?_,hrange,
    divergence_of_limit limU,?_⟩
  · intro T hT
    refine ⟨‖z‖+768/(1-T),?_⟩
    intro t ht x
    have hmem : t ∈ Ico 0 1 := ⟨ht.1,ht.2.trans_lt hT.2⟩
    apply add_le_add (isMaxOn_iff.mp hmax _ (hrange t hmem x))
    exact (hi t hmem x).trans <|
      div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hT.2) (by linarith [ht.2])
  · intro t ht
    have hb : BddAbove (range (fun x : ℝ ↦ ‖deriv (u t) x‖)) :=
      ⟨768/(1-t), by rintro _ ⟨x,rfl⟩; exact hi t ht x⟩
    refine ⟨?_,ciSup_le (hi t ht)⟩
    apply le_of_forall_lt
    intro B hB
    obtain ⟨x,hx⟩ := lo t ht B hB
    exact hx.trans_le (le_ciSup hb x)

theorem theorem31_from_local (localInput : LocalInput) : Theorem31 := by
  let u := packedFromLocal localInput
  obtain ⟨hu,hstrip,hK,hd,hg⟩ := packed_witness_from_local localInput
  refine ⟨Geometry.analyticFlux_statement.of_le le_top, PaperFrozen.smoothLD_flux,
    Geometry.strictLD_statement,PaperFrozen.symmetrizable_flux,
    fun i ↦ (Structure.rightSmooth i).of_le le_top,
    fun U ↦ ⟨Structure.frameIndependent U,Structure.rightEig U⟩,
    Structure.allThreeNonInvolutive,Structure.noLocalInvariant,
    SingleDatum.dataClass_from_paper,(fun x ↦ (SingleDatum.fixed_datum_bounds x).2),Datum.not_uniform_deriv,PaperFrozen.K_compact,
    ⟨u,hu,hstrip,hK,hd,hg⟩,?_⟩
  intro H
  have hinit : ∃ K₀ : Set V, IsCompact K₀ ∧ K₀ ⊆ univ ∧ ∀ x, datum x ∈ K₀ := by
    refine ⟨PaperFrozen.K,PaperFrozen.K_compact,subset_univ _,fun x ↦ ?_⟩
    rw [← hu.2.1 x]
    exact hK 0 ⟨le_rfl,zero_lt_one⟩ x
  obtain ⟨C,hB⟩ := H 3 (by decide) univ isOpen_univ flux
    (Geometry.analyticFlux_statement.of_le le_top).contDiffOn (H1H3_of_smooth PaperFrozen.smoothLD_flux)
    PaperFrozen.symmetrizable_flux datum SingleDatum.dataClass_from_paper hinit 1 zero_lt_one u hu
    ⟨PaperFrozen.K,PaperFrozen.K_compact,subset_univ _,hK⟩
  obtain ⟨t,ht,x,hx⟩ := hd C 0 ⟨le_rfl,zero_lt_one⟩
  exact (not_lt_of_ge (hB t ⟨ht.1.le,ht.2⟩ x)) hx

end MajdaGradientBlowup.Proofs.PaperRoute
