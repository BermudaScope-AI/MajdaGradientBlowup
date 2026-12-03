import MajdaGradientBlowup.Proofs.QuotedTheorem69
import MajdaGradientBlowup.Proofs.SobolevContinuation

/-! SP1, the contradiction after (R81) and the bootstrap on the assumed local lifespan.
The energy inequality, energy comparison and continuation alternative are projections of
the quoted theorem about this same physical solution. -/

noncomputable section
open MajdaGradientBlowup Set
open scoped Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

theorem sp1_finite_from_quote {S ε τ a b C T₁ : ℝ} {k : ℕ}
    (Q : Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux)
      Geometry.symmetrizer k (packetDatum ε) T₁ a b C)
    (hT : Q.Tstar = (τ : WithTop ℝ)) (_hS : S < 1) (ha : 0 < a) (hC : 0 ≤ C)
    (atFirstOrder : ∀ t ∈ Ico 0 (min τ S), ∀ x,
      Q.u t x ∈ PaperFrozen.Khalf ∧ ‖deriv (Q.u t) x‖ ≤ 768/(1-S) ∧
        ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖ ≤ 768/(1-S)) :
    S < τ := by
  by_contra! hbad
  rw [min_eq_left hbad] at atFirstOrder
  have hlife : Ico 0 τ = lifetime Q.Tstar := by
    ext t
    simp only [lifetime, hT, mem_setOf_eq, WithTop.coe_lt_coe, mem_Ico]
  have hτ : 0 < τ := by
    have hh := Q.in_lifetime
    rw [hT, WithTop.coe_lt_coe] at hh
    exact Q.local_pos.trans hh
  let E := SobolevJets.energyWith Geometry.symmetrizer Q.u Q.J k
  let M₁ : ℝ := 768/(1-S)
  have hK (t : ℝ) (ht : t ∈ Ico 0 τ) (x : ℝ) :
      Q.u t x ∈ PaperFrozen.K :=
    PaperFrozen.Khalf_subset (atFirstOrder t ht x).1
  have hd : ∀ t ∈ Ico 0 τ, ∃ d, HasDerivWithinAt E d (Ici 0) t ∧
      d ≤ C * (1 + (⨆ x : ℝ, ‖deriv (Q.u t) x‖) +
          (⨆ x : ℝ, ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖))^2 * (1+E t) := by
    apply Q.energy_inequality (Ico 0 τ) inferInstance hlife.le hK
    refine ⟨M₁+M₁, fun t ht x y ↦ ?_⟩
    exact add_le_add (atFirstOrder t ht x).2.1 (atFirstOrder t ht y).2.2
  have hcomparison (t : ℝ) (ht : t ∈ Ico 0 τ) :
      a * SobolevJets.squaredNorm Q.J k t ≤ E t :=
    (comparison_from_quote Q (hlife ▸ ht) (hK t ht)).1
  have hnorm_nonneg (t : ℝ) : 0 ≤ SobolevJets.squaredNorm Q.J k t := by
    change 0 ≤ SobolevJets.squaredNormOfFamily Q.J k t
    rw [← square_normHk]
    positivity
  have hcont : ContinuousOn E (Ico 0 τ) := by
    intro t ht
    obtain ⟨d, hder, _⟩ := hd t ht
    exact hder.continuousWithinAt.mono (fun _ ht' ↦ ht'.1)
  have h_ineq : ∀ t ∈ Ico 0 τ, ∃ d, HasDerivWithinAt E d (Ici t) t ∧
      d ≤ (C * (1+1536/(1-S))^2) * (1+E t) := by
    intro t ht
    obtain ⟨d,hder,hbound⟩ := hd t ht
    let Dₓ := ⨆ x : ℝ, ‖deriv (Q.u t) x‖
    let Dₜ := ⨆ x : ℝ, ‖derivWithin (fun s ↦ Q.u s x) (Ici 0) t‖
    have h₁ : Dₓ ≤ M₁ := ciSup_le (fun x ↦ (atFirstOrder t ht x).2.1)
    have h₂ : Dₜ ≤ M₁ := ciSup_le (fun x ↦ (atFirstOrder t ht x).2.2)
    have h₁₀ : 0 ≤ Dₓ := (norm_nonneg _).trans
      (le_ciSup ⟨M₁, range_subset_iff.mpr (fun x ↦ (atFirstOrder t ht x).2.1)⟩ 0)
    have h₂₀ : 0 ≤ Dₜ := (norm_nonneg _).trans
      (le_ciSup ⟨M₁, range_subset_iff.mpr (fun x ↦ (atFirstOrder t ht x).2.2)⟩ 0)
    have hspan : 1 + Dₓ + Dₜ ≤ 1 + 1536/(1-S) := calc
      _ ≤ 1 + M₁ + M₁ := by linarith only [h₁,h₂]
      _ = _ := by dsimp [M₁]; ring
    have hE : 0 ≤ E t := (mul_nonneg ha.le (hnorm_nonneg t)).trans (hcomparison t ht)
    refine ⟨d, hder.mono (fun _ hs ↦ ht.1.trans hs), hbound.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hspan 2) hC)
      (by positivity)
  obtain ⟨M,hM⟩ := SobolevContinuation.uniform_of_energy_ineq E hτ hbad
    (mul_nonneg hC (sq_nonneg _)) hcont h_ineq
  have hM0 : 0 ≤ M := (mul_nonneg ha.le (hnorm_nonneg 0)).trans
    ((hcomparison 0 ⟨le_rfl,hτ⟩).trans (hM 0 ⟨le_rfl,hτ⟩))
  have hcompact : IsCompact PaperFrozen.Khalf := PaperCompact.paperCompact_isCompact _
  obtain ⟨t, ht, hlarge⟩ := contained_continuation_from_quote Q hT hcompact (subset_univ _)
    (fun t ht x ↦ (atFirstOrder t ht x).1) (Real.sqrt (M/a)) 0 ⟨le_rfl,hτ⟩
  have hsquared := pow_lt_pow_left₀ hlarge (Real.sqrt_nonneg (M/a)) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (div_nonneg hM0 ha.le), square_normHk] at hsquared
  have hlo := (div_lt_iff₀ ha).mp hsquared
  have hmem : t ∈ Ico 0 τ := ⟨ht.1.le, ht.2⟩
  have hlo' : M < a * SobolevJets.squaredNorm Q.J k t := by
    simpa only [SobolevJets.squaredNorm, mul_comm] using hlo
  exact (not_lt_of_ge ((hcomparison t hmem).trans (hM t hmem))) hlo'

end MajdaGradientBlowup.Proofs.PaperRoute
