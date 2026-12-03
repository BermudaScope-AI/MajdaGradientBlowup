import MajdaGradientBlowup.Proofs.Quoted69Final

/-! Check the higher regularity statements on the very sum used in Theorem 3.1. -/
open MajdaGradientBlowup Set MajdaGradientBlowup.Proofs MajdaGradientBlowup.Proofs.PaperRoute

example (hLocal : CitedSobolevLocalTheory) (hUniform : CitedUniformSobolevEmbedding)
    (hEnergy : CitedSobolevEnergyTools) (hEmbed : QuotedEmbeddingOrder) :
    let h69 := theorem69_from_standard_results hLocal hUniform hEnergy
    let L := localInput_from_quoted69 h69 (embeddingH3_of_embeddingOrder hEmbed)
    let u := packedFromLocal L
    Higher.JointSmoothOnWindow u ∧ ∀ t ∈ Ico 0 (1:ℝ),
      ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (u t)) x‖) :=
  packed_regularities_from_citations hLocal hUniform hEnergy hEmbed
