import MajdaLi.Proofs.MainResult
import MajdaLi.Proofs.ConePhysical
import MajdaLi.Proofs.PaperSP

/-! The comparison in §8, using the manuscript's local Sobolev input and
its backward-cone proof of Lemma 2.5. -/

noncomputable section
open Set MajdaLi
namespace MajdaLi.Proofs

theorem li_estimate_false_from_local (h : PaperRoute.LocalInput) : ¬ LiEstimateForTheseData := by
  let u := PaperRoute.packedFromLocal h
  obtain ⟨hcl,_,hk,hi,lo⟩ := PaperCompact.glued_in_exact_compact (PaperRoute.assemblyPacket h)
  have hc := fromPacketClass hcl
  have hu : UniqueOnTruncatedStrips u := by
    intro T hT
    have hrest := hc.restrict (show Icc 0 T ⊆ Ico (0:ℝ) 1 from fun t ht ↦ ⟨ht.1,ht.2.trans_lt hT.2⟩)
    exact ⟨hrest, fun v hv ↦ ConeEnergy.physical_unique hrest hv⟩
  intro H
  have hd := divergence_of_limit (gradient_norm_limit hi lo)
  obtain ⟨z,_,_,hz,hbound⟩ := compactMaximumForLi
    (fun t ht x ↦ PaperFrozen.Khalf_subset (hk t ht x)) hd
  obtain ⟨C,_,hgrad⟩ := H u hu ⟨‖z‖,hz,hbound⟩
  obtain ⟨t,ht,x,hx⟩ := hd C 0 ⟨le_rfl,zero_lt_one⟩
  exact (not_lt_of_ge (hgrad t ht t ⟨ht.1.le,le_rfl⟩ x)) hx

end MajdaLi.Proofs
