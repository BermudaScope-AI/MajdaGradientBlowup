import MajdaGradientBlowup.PaperSymmetrizer
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Weak spatial jets of a physical three-component trajectory on the line. All integrals in
the integer Sobolev energy use the selected L² representatives of its distributional derivatives;
the highest weak derivative is not defined by totalizing a pointwise derivative. -/
noncomputable section
open Set MeasureTheory MajdaGradientBlowup
open scoped ContDiff Topology BigOperators

namespace MajdaGradientBlowup.Proofs.SobolevJets

abbrev JetFamily (m : ℕ) := ℕ → MajdaGradientBlowup.Field m
abbrev Jets := JetFamily 3

def WeakJetFamilyOn {m : ℕ} (u : MajdaGradientBlowup.Field m) (J : JetFamily m) (k : ℕ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x, J 0 t x = u t x) ∧
  (∀ t ∈ I, ∀ j ≤ k, ∀ i : Fin m, MemLp (fun x ↦ J j t x i) 2 volume) ∧
  ∀ t ∈ I, ∀ j < k, ∀ i : Fin m, ∀ η : ℝ → ℝ,
    ContDiff ℝ ∞ η → HasCompactSupport η →
    (∫ x : ℝ, η x * J (j+1) t x i) = -(∫ x : ℝ, deriv η x * J j t x i)

def WeakJetOn := WeakJetFamilyOn (m := 3)

def squaredNormOfFamily {m : ℕ} (J : JetFamily m) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ∫ x : ℝ, ∑ i : Fin m, (J j t x i)^2

def squaredNorm := squaredNormOfFamily (m := 3)

def energyWith {m : ℕ} (S : MajdaGradientBlowup.State m → Matrix (Fin m) (Fin m) ℝ)
    (u : MajdaGradientBlowup.Field m) (J : JetFamily m) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ∫ x : ℝ, dotProduct (J j t x)
    ((S (u t x)).mulVec (J j t x))

def energy := energyWith Geometry.symmetrizer

def EnergyIntegrable (u : MajdaGradientBlowup.Field 3) (J : Jets) (k : ℕ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ j ≤ k,
    Integrable (fun x ↦ ∑ i : Fin 3, (J j t x i)^2) ∧
    Integrable (fun x ↦ dotProduct (J j t x) ((Geometry.symmetrizer (u t x)).mulVec (J j t x)))

/-- A Hilbert-space representative on each time slice. Outside the specified lifetime its
value is immaterial. WeakJetOn guarantees membership at every time that is used. -/
def lpSliceOfFamily {m : ℕ} (J : JetFamily m) (j : ℕ) (i : Fin m) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp (fun x ↦ J j t x i) 2 volume then h.toLp _ else 0

def lpSlice := lpSliceOfFamily (m := 3)

/-- The componentwise L² time regularity implied by C_t H^k and C¹_t H^(k-1). -/
def TimeRegularFamilyOn {m : ℕ} (J : JetFamily m) (k : ℕ) (I : Set ℝ) : Prop :=
  (∀ j ≤ k, ∀ i, ContinuousOn (lpSliceOfFamily J j i) I) ∧
    ∀ j < k, ∀ i, ContDiffOn ℝ 1 (lpSliceOfFamily J j i) I

def TimeRegularOn := TimeRegularFamilyOn (m := 3)

end MajdaGradientBlowup.Proofs.SobolevJets
