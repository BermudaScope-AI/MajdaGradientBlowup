import MajdaLi.Proofs.Quoted69Mixed
import MajdaLi.Proofs.LiResult

/-! The regularity and Li estimates refer to the same explicitly selected sum
used in the proof of the main theorem. -/

noncomputable section
open MajdaLi Set

namespace MajdaLi.Proofs

theorem li_estimate_false_from_citations (hLocal : PaperRoute.CitedSobolevLocalTheory)
    (hUniform : PaperRoute.CitedUniformSobolevEmbedding)
    (hEnergy : PaperRoute.CitedSobolevEnergyTools)
    (hEmbed : PaperRoute.QuotedEmbeddingH3) : ¬ LiEstimateForTheseData :=
  li_estimate_false_from_local (PaperRoute.localInput_from_quoted69
    (PaperRoute.theorem69_from_standard_results hLocal hUniform hEnergy) hEmbed)

namespace PaperRoute

theorem packed_regularities_from_citations (hLocal : CitedSobolevLocalTheory)
    (hUniform : CitedUniformSobolevEmbedding) (hEnergy : CitedSobolevEnergyTools)
    (hEmbed : QuotedEmbeddingOrder) :
    let h69 := theorem69_from_standard_results hLocal hUniform hEnergy
    let L := localInput_from_quoted69 h69 (embeddingH3_of_embeddingOrder hEmbed)
    let u := packedFromLocal L
    Higher.JointSmoothOnWindow u ∧ ∀ t ∈ Ico 0 (1:ℝ),
      ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (u t)) x‖) := by
  let h69 := theorem69_from_standard_results hLocal hUniform hEnergy
  have eq : Higher.packedTime (selectedField (selectedFromCitations h69 hEmbed)) =
      packedFromLocal (localInput_from_quoted69 h69 (embeddingH3_of_embeddingOrder hEmbed)) :=
    selected_eq_packed _
  have hs := packed_joint_from_citations h69 hEmbed h3_uniqueness_for_packet
  have h2 (t : ℝ) (ht : t ∈ Ico 0 (1:ℝ)) :=
    second_of_smooth_selected_packets _ (selected_joint_from_citations h69 hEmbed h3_uniqueness_for_packet) ht
  rw [eq] at hs h2
  exact ⟨hs, h2⟩

end PaperRoute
end MajdaLi.Proofs
