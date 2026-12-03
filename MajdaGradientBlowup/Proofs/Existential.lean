import MajdaGradientBlowup.Proofs.PaperSP

/-! Original existential quantifiers in Theorem 3.1.
Grounding the coframe in the inverse of the chosen eigenbasis keeps non-richness a property
of the very same flux appearing in the conservation law. -/
noncomputable section
open Set MajdaGradientBlowup
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs

def Rich (L : V → Geometry.Mat) : Prop :=
  ∀ u : V, ∃ O : Set V, IsOpen O ∧ u ∈ O ∧
    ∀ i : Fin 3, ∃ w g : V → ℝ, ContDiffOn ℝ 2 w O ∧
      ∀ v ∈ O, g v ≠ 0 ∧ ∀ h, fderiv ℝ w v h = g v * (L v).mulVec h i

def ConstantFrameNotRich (f : V → V) : Prop :=
  ∃ (speed : Fin 3 → ℝ) (r : Fin 3 → V → V) (L : V → Geometry.Mat),
    StrictMono speed ∧ (∀ i, ContDiff ℝ ∞ (r i)) ∧
    (∀ u, LinearIndependent ℝ (fun i ↦ r i u) ∧ ∀ i,
      fderiv ℝ f u (r i u) = speed i • r i u) ∧
    (∀ u i j, (L u).mulVec (r j u) i = (1 : Geometry.Mat) i j) ∧ ¬ Rich L

/-- Fixed m=3, G=ℝ³ and finite terminal time 1, with the flux, datum, and common
physical solution existentially quantified just as in (a)--(e). -/
def PrintedTheorem31 : Prop :=
  ¬ Proposition22 ∧ ∃ (f : V → V) (φ : ℝ → V) (u : MajdaGradientBlowup.Field 3),
    ContDiff ℝ ∞ f ∧ DataClass φ ∧ H1H3 univ f ∧
    PaperFrozen.SymmetrizableOn univ f ∧ ConstantFrameNotRich f ∧
    C1SolutionOn univ f φ u (Ico 0 1) ∧ ProperStripBounds u 1 ∧
    FixedRange univ u (Ico 0 1) ∧ DivergenceAt u 1

theorem existential_of_explicit (h : Theorem31) : PrintedTheorem31 := by
  obtain ⟨hf,hld,_,hs,hr,hrbasis,_,hn,hdata,_,_,hk,⟨u,hclass,hstrip,htrap,hd,_⟩,hneg⟩ := h
  let L := fun U : V ↦ (Geometry.coeff (Geometry.chartEquiv.symm U)).L
  refine ⟨hneg,flux,datum,u,hf,hdata,H1H3_of_smooth hld,hs,
    ⟨speeds,Structure.right,L,?_,hr,hrbasis,?_,?_⟩,hclass,hstrip,
    ⟨PaperFrozen.K,hk,subset_univ _,htrap⟩,hd⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact neg_one_lt_zero
    · exact zero_lt_one
  · exact Structure.physical_duality
  · intro hrich
    obtain ⟨O,hO,hzero,hinv⟩ := hrich (0 : V)
    exact hn 0 O hO ⟨_,hzero⟩ (hinv 0)

theorem printed_theorem31_from_local (h : PaperRoute.LocalInput) : PrintedTheorem31 :=
  existential_of_explicit (PaperRoute.theorem31_from_local h)

end MajdaGradientBlowup.Proofs
