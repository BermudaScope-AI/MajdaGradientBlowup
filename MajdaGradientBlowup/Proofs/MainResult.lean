import MajdaGradientBlowup.Proofs.Statement
import MajdaGradientBlowup.Proofs.Frobenius

/-! The exact finite-time witness and judgement of v10 Theorem 3.1.
The witness is supplied by the original single-packet argument. -/
noncomputable section
open MajdaGradientBlowup Set Filter
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs

/-- The unbounded limsup in (e), expressed without totalizing an unbounded real supremum. -/
def DivergenceAt {m : ℕ} (u : MajdaGradientBlowup.Field m) (T₀ : ℝ) : Prop :=
  ∀ B : ℝ, ∀ τ ∈ Ico 0 T₀, ∃ t ∈ Ioo τ T₀, ∃ x, B < ‖deriv (u t) x‖

theorem divergence_of_limit {m : ℕ} {u : MajdaGradientBlowup.Field m}
    (hl : Tendsto (fun t ↦ ⨆ x : ℝ, ‖deriv (u t) x‖) (𝓝[<] (1:ℝ)) atTop) :
    DivergenceAt u 1 := by
  intro B τ hτ
  have hhigh := (tendsto_atTop.1 hl) (B+1)
  have htime : ∀ᶠ t in 𝓝[<] (1:ℝ), τ < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ.2)
  have hbefore : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hbefore, hg⟩ := (htime.and (hbefore.and hhigh)).exists
  refine ⟨t, ⟨ht, hbefore⟩, ?_⟩
  by_contra! h
  have hsup : (⨆ x : ℝ, ‖deriv (u t) x‖) ≤ B := ciSup_le h
  linarith

/-- The data and flux are fixed definitions, not existential parameters to be chosen later. -/
def Theorem31 : Prop :=
  ContDiff ℝ ∞ flux ∧ PaperFrozen.SmoothLDOn univ flux ∧ StrictLDOn univ flux ∧
    PaperFrozen.SymmetrizableOn univ flux ∧
    (∀ i, ContDiff ℝ ∞ (Structure.right i)) ∧
    (∀ U, LinearIndependent ℝ (fun i ↦ Structure.right i U) ∧ ∀ i,
      fderiv ℝ flux U (Structure.right i U) = speeds i • Structure.right i U) ∧
    Structure.AllThreeNonInvolutive ∧ Structure.NoLocalInvariant ∧
    DataClass datum ∧ (∀ x, ‖deriv datum x‖ ≤ 64) ∧ ¬ UniformContinuous (deriv datum) ∧
    IsCompact PaperFrozen.K ∧
    (∃ u : MajdaGradientBlowup.Field 3, C1SolutionOn univ flux datum u (Ico 0 1) ∧ ProperStripBounds u 1 ∧
      (∀ t ∈ Ico 0 1, ∀ x, u t x ∈ PaperFrozen.K) ∧
      DivergenceAt u 1 ∧ (∀ t ∈ Ico 0 1,
        (32/(1-t)-1)/6 ≤ ⨆ x : ℝ, ‖deriv (u t) x‖ ∧
        (⨆ x : ℝ, ‖deriv (u t) x‖) ≤ 768/(1-t))) ∧
    ¬ Proposition22

/-- The competitor is compared only on the closed strip where both fields solve the PDE. -/
def UniqueOnTruncatedStrips (u : MajdaGradientBlowup.Field 3) : Prop :=
  ∀ T ∈ Ioo (0:ℝ) 1, C1SolutionOn univ flux datum u (Icc 0 T) ∧
    ∀ v : MajdaGradientBlowup.Field 3, C1SolutionOn univ flux datum v (Icc 0 T) →
      ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x

/-- The (4.14) to (4.15) implication specialized to this fixed datum, flux, and finite time.
The state constant and the gradient constant each have to work for every T < 1. -/
def BoundedStateGradientEstimate : Prop :=
  ∀ u : MajdaGradientBlowup.Field 3, UniqueOnTruncatedStrips u →
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ C₀) →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x, ‖deriv (u t) x‖ ≤ C₁

/-- Section 8 uses the actual maximum of the state norm on the fixed compact.
If this maximum were zero, every spatial profile would be the constant zero. -/
theorem compactMaximumForEstimate {u : MajdaGradientBlowup.Field 3}
    (hr : ∀ t ∈ Ico (0:ℝ) 1, ∀ x, u t x ∈ PaperFrozen.K) (hd : DivergenceAt u 1) :
    ∃ z ∈ PaperFrozen.K, (∀ y ∈ PaperFrozen.K, ‖y‖ ≤ ‖z‖) ∧ 0 < ‖z‖ ∧
      ∀ T ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ ‖z‖ := by
  obtain ⟨z,hz,hmax⟩ := PaperFrozen.K_compact.exists_isMaxOn
    ⟨u 0 0,hr 0 ⟨le_rfl,zero_lt_one⟩ 0⟩ (f := fun y : V ↦ ‖y‖) continuous_norm.continuousOn
  have hm := isMaxOn_iff.mp hmax
  refine ⟨z,hz,hm,?_,fun T hT t ht x ↦ hm _ (hr t ⟨ht.1,ht.2.trans_lt hT.2⟩ x)⟩
  by_contra! hn
  obtain ⟨t,ht,x,hx⟩ := hd 0 0 ⟨le_rfl,zero_lt_one⟩
  have ez : u t = (fun _ ↦ (0:V)) := funext fun y ↦ norm_eq_zero.mp
    (le_antisymm ((hm _ (hr t ⟨ht.1.le,ht.2⟩ y)).trans hn) (norm_nonneg _))
  simp [ez] at hx

end MajdaGradientBlowup.Proofs
