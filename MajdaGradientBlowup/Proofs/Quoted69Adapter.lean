import MajdaGradientBlowup.Proofs.Existential
import MajdaGradientBlowup.Proofs.Quoted69Energy
import MajdaGradientBlowup.Proofs.Quoted69Profiles
import MajdaGradientBlowup.Proofs.Sobolev69Theorem

/-! From the cited theorem and the paper's one-dimensional embedding to the
local physical packet in the original proof of Proposition 6.13. All projections
are about the same (U^\varepsilon) and the same weak derivatives selected by
Theorem 6.9. No conclusion of the tracking argument is used in this interface. -/

noncomputable section
open MajdaGradientBlowup Set

namespace MajdaGradientBlowup.Proofs.PaperRoute

theorem small_from_packet_threshold {S ε : ℝ} (hS : S ∈ Ioo (0:ℝ) 1)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) : ε ≤ (1/3106368 : ℝ) := by
  have hpow : (1-S)^326402 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hS.2.le) (sub_le_self _ hS.1.le)
  calc
    ε ≤ (1/3106368 : ℝ)*(1-S)^326402 := hf
    _ ≤ (1/3106368 : ℝ)*1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := mul_one _

theorem localInput_from_quoted69 (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingH3) :
    LocalInput := by
  intro S hS ε hε hf
  obtain ⟨a,b,C,T₁,ha,_,hC,⟨Q⟩⟩ :=
    invoke_quoted69 h69 hε (small_from_packet_threshold hS hf) 3 (by decide)
  obtain ⟨τ,hτ,hwindow,hfinite,hu,hweak,htime⟩ :=
    quoted69_physical_lifespan (S := S) Q hS.1.le
  obtain ⟨E⟩ := hEmbed Q.u Q.J τ hτ hu.1.continuousOn hweak htime
  refine ⟨{
    τ := τ
    τpos := hτ
    Y := inverseChartField Q.u
    solution := ?_
    twice := inverseChartField_joint_c2 hu E
    v := stateProfile E
    p := projectedProfile E
    cv := stateProfile_continuous E
    cp := projectedProfile_continuous E
    spatialDerivative := E.first
    spatialDerivative_continuous := E.firstTime.continuousOn
    spatialDerivative_eval := ?_
    vcoord := fun _ ht x ↦ stateProfile_chart E ht x
    pcoord := fun _ ht x ↦ projectedProfile_gauge E ht x
    jets := Q.J
    weak_on_lifetime := ?_
    time_regular := ?_
    integrands := ?_
    quoted_energy := ?_
    quoted_CT := ?_
  }⟩
  · rw [physical_inverseChartField]
    exact classical_of_embedding hu E
  · intro t ht x
    rw [physical_inverseChartField]
    exact (E.spatial_deriv ht x).symm
  · rw [physical_inverseChartField]
    exact hweak
  · intro T hT
    have hsub : Icc 0 T ⊆ Ico 0 τ :=
      fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT.2⟩
    exact ⟨fun j hj i ↦ (htime.1 j hj i).mono hsub,
      fun j hj i ↦ (htime.2 j hj i).mono hsub⟩
  · rw [physical_inverseChartField]
    exact integrands_from_quote Q (fun t ht ↦ hwindow ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  · rw [physical_inverseChartField]
    exact energy_bounds_from_quote Q hwindow ha hC
  · rw [physical_inverseChartField]
    exact ct_bound_from_quote Q hfinite

end MajdaGradientBlowup.Proofs.PaperRoute

namespace MajdaGradientBlowup.Proofs

/-- The manuscript's main theorem from local Sobolev theory, embedding,
and the standard weak differentiation, mollification and tame estimates
used in the manuscript. The four conclusions of Theorem 6.9 are derived. -/
theorem printed_theorem31_from_citations (hLocal : PaperRoute.CitedSobolevLocalTheory)
    (hUniform : PaperRoute.CitedUniformSobolevEmbedding)
    (hEnergy : PaperRoute.CitedSobolevEnergyTools)
    (hEmbed : PaperRoute.QuotedEmbeddingH3) : PrintedTheorem31 :=
  printed_theorem31_from_local
    (PaperRoute.localInput_from_quoted69
      (PaperRoute.theorem69_from_standard_results hLocal hUniform hEnergy) hEmbed)

end MajdaGradientBlowup.Proofs
