import MajdaGradientBlowup.Proofs.Quoted69Adapter

/-! Theorem 3.1 with only the lower-level cited premises. -/

open MajdaGradientBlowup.Proofs.PaperRoute

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedTheorem69 :=
  theorem69_from_standard_results

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedEmbeddingH3 → MajdaGradientBlowup.Proofs.PrintedTheorem31 :=
  MajdaGradientBlowup.Proofs.printed_theorem31_from_citations
