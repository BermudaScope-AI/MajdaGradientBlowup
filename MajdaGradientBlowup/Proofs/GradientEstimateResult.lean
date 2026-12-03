import MajdaGradientBlowup.Proofs.MainResult
import MajdaGradientBlowup.Proofs.ConePhysical
import MajdaGradientBlowup.Proofs.PaperSP

/-! The comparison in §8, using the manuscript's local Sobolev input and
its backward-cone proof of Lemma 2.5. -/

noncomputable section
open Set MajdaGradientBlowup
namespace MajdaGradientBlowup.Proofs

theorem gradient_estimate_false_from_local (h : PaperRoute.LocalInput) : ¬ BoundedStateGradientEstimate := by
  let u := PaperRoute.packedFromLocal h
  obtain ⟨hcl,_,hk,hi,lo⟩ := PaperCompact.glued_in_exact_compact (PaperRoute.assemblyPacket h)
  have hc := fromPacketClass hcl
  have hu : UniqueOnTruncatedStrips u := by
    intro T hT
    have hrest := hc.restrict (show Icc 0 T ⊆ Ico (0:ℝ) 1 from fun t ht ↦ ⟨ht.1,ht.2.trans_lt hT.2⟩)
    exact ⟨hrest, fun v hv ↦ ConeEnergy.physical_unique hrest hv⟩
  intro H
  have hd := divergence_of_limit (gradient_norm_limit hi lo)
  obtain ⟨z,_,_,hz,hbound⟩ := compactMaximumForEstimate
    (fun t ht x ↦ PaperFrozen.Khalf_subset (hk t ht x)) hd
  obtain ⟨C,_,hgrad⟩ := H u hu ⟨‖z‖,hz,hbound⟩
  obtain ⟨t,ht,x,hx⟩ := hd C 0 ⟨le_rfl,zero_lt_one⟩
  exact (not_lt_of_ge (hgrad t ht t ⟨ht.1.le,le_rfl⟩ x)) hx

end MajdaGradientBlowup.Proofs
