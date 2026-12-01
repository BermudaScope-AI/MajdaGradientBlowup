import V10.Quoted69Adapter

/-! Theorem 3.1 with only the lower-level cited premises. -/

open V10.PaperRoute

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedTheorem69 :=
  theorem69_from_standard_results

example : CitedSobolevLocalTheory → CitedUniformSobolevEmbedding →
    CitedSobolevEnergyTools → QuotedEmbeddingH3 → V10.PrintedTheorem31 :=
  V10.printed_theorem31_from_citations
