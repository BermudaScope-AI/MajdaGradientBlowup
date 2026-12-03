import MajdaGradientBlowup.Proofs.SobolevJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The energy step in SP1 and the fixed-packet regularity argument in §6.6.
This module proves the continuation inference from CT, EQ and EEineq for the same field,
using actual Lebesgue integrals of its derivatives. It does not postulate a PDE theorem. -/

noncomputable section
open Set Filter MajdaGradientBlowup MeasureTheory
open scoped Topology BigOperators

namespace MajdaGradientBlowup.Proofs.SobolevContinuation

abbrev sobolevSq := SobolevJets.squaredNorm
abbrev symEnergy := SobolevJets.energy

/-- The jet contains representatives of the actual L² weak derivatives of u. -/
def RegularEnergyIntegrands (u : MajdaGradientBlowup.Field 3) (J : SobolevJets.Jets) (k : ℕ) (I : Set ℝ) : Prop :=
  SobolevJets.WeakJetOn u J k I ∧ SobolevJets.EnergyIntegrable u J k I

/-- Grönwall on a proper, half-open lifetime. One common exponential bound works
at every earlier time. Only an upper differential inequality is used. -/
theorem uniform_of_energy_ineq (E : ℝ → ℝ) {τ S D : ℝ} (_hτ : 0 < τ) (hS : τ ≤ S)
    (hD : 0 ≤ D) (hc : ContinuousOn E (Ico 0 τ))
    (hd : ∀ t ∈ Ico 0 τ, ∃ d, HasDerivWithinAt E d (Ici t) t ∧ d ≤ D*(1+E t)) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 τ, E t ≤ M := by
  let F := fun t ↦ 1 + E t
  let dF := fun t ↦ if ht : t ∈ Ico 0 τ then (hd t ht).choose else 0
  let a := max (F 0) 0
  have ha : 0 ≤ a := le_max_right _ _
  refine ⟨a * Real.exp (D*S), ?_⟩
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hi {s : ℝ} (hs : s ∈ Ico 0 t) : s ∈ Ico 0 τ := ⟨hs.1,hs.2.trans ht.2⟩
  have hder (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt F (dF s) (Ici s) s := by
    simpa only [F,dF,dif_pos (hi hs),zero_add] using ((hd s (hi hs)).choose_spec.1.const_add 1)
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := F) (f' := dF) (δ := a)
    (K := D) (ε := 0) (a := 0) (b := t) (continuousOn_const.add (hc.mono hsub))
    (fun s hs _ hb ↦ (hder s hs).liminf_right_slope_le hb)
    (le_max_left _ _) (fun s hs ↦ by
      simpa only [F,dF,dif_pos (hi hs),add_zero] using (hd s (hi hs)).choose_spec.2)
    t ⟨ht.1,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at h
  have hmono := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.le.trans hS) hD)) ha
  change 1+E t ≤ _ at h
  linarith only [h,hmono]

/-- SP1 contradiction, assuming the consequences of the external Sobolev
theorem on this actual packet and the bounds on its range and first derivatives.
The finite case of the maximal lifetime suffices: an infinite lifetime already exceeds S. -/
theorem cannot_stop_by_S (u : Field 3) (J : SobolevJets.Jets) (k : ℕ) {τ S a CK : ℝ} (hτ : 0 < τ)
    (_hS : S < 1) (ha : 0 < a) (hC : 0 ≤ CK)
    (_hregular : RegularEnergyIntegrands u J k (Ico 0 (min τ S)))
    (hcomp : ∀ t ∈ Ico 0 (min τ S), a*sobolevSq J k t ≤ symEnergy u J k t)
    (hcont : ContinuousOn (symEnergy u J k) (Ico 0 (min τ S)))
    (hEE : ∀ t ∈ Ico 0 (min τ S), ∃ d,
      HasDerivWithinAt (symEnergy u J k) d (Ici t) t ∧
        d ≤ CK * (1+1536/(1-S))^2 * (1+symEnergy u J k t))
    (hCT : τ ≤ S → ∀ B : ℝ, ∃ t ∈ Ico 0 τ, B < sobolevSq J k t) :
    S < τ := by
  by_contra! hfail
  rw [min_eq_left hfail] at hcomp hcont hEE _hregular
  have hD : 0 ≤ CK*(1+1536/(1-S))^2 := mul_nonneg hC (sq_nonneg _)
  obtain ⟨M,hM⟩ := uniform_of_energy_ineq (symEnergy u J k) hτ hfail hD hcont hEE
  obtain ⟨t,ht,hlarge⟩ := hCT hfail (M/a)
  have hlo := (div_lt_iff₀ ha).mp hlarge
  nlinarith only [hlo,hcomp t ht,hM t ht]

end MajdaGradientBlowup.Proofs.SobolevContinuation
