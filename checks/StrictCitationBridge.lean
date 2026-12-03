import MajdaLi.Proofs.Quoted69Adapter

/-! Theorem 3.1 with only the lower-level cited premises. -/

open MajdaLi.Proofs.PaperRoute

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedTheorem69 :=
  theorem69_from_standard_results

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedEmbeddingH3 → MajdaLi.Proofs.PrintedTheorem31 :=
  MajdaLi.Proofs.printed_theorem31_from_citations
