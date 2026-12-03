import MajdaGradientBlowup.Transport
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Sequences

noncomputable section

open Filter Set
open scoped ZeroAtInfty Topology

namespace MajdaGradientBlowup.Transport

abbrev ProfilePair := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)

/-- A function together with its genuine continuous spatial derivative, both vanishing at infinity. -/
def spatialGraph : Submodule ℝ ProfilePair where
  carrier := {v | ∀ x : ℝ, HasDerivAt v.1 (v.2 x) x}
  zero_mem' := fun x ↦ hasDerivAt_const x 0
  add_mem' hf hg x := (hf x).add (hg x)
  smul_mem' a _ hf x := (hf x).const_mul a

theorem spatialGraph_closed : IsClosed (spatialGraph : Set ProfilePair) := by
  apply isSeqClosed_iff_isClosed.mp
  intro v w hv hw
  have he₁ : Tendsto (fun n ↦ (v n).1) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hw
  have he₂ : Tendsto (fun n ↦ (v n).2) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hw
  have h₁ := ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp he₁
  have h₂ := ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp he₂
  intro x
  exact hasDerivAt_of_tendstoUniformly h₂ (Eventually.of_forall hv) h₁.tendsto_at x

abbrev SpatialC1 := ↥spatialGraph

instance : CompleteSpace SpatialC1 := spatialGraph_closed.completeSpace_coe

/-- Spatial translations in the Banach space of first derivatives. -/
def shiftC1 (a : ℝ) (v : SpatialC1) : SpatialC1 :=
  ⟨(shift a v.val.1, shift a v.val.2), by
    intro x
    change HasDerivAt (fun y : ℝ ↦ v.val.1 (y+a)) (v.val.2 (x+a)) x
    have h := (v.property (x+a)).comp x ((hasDerivAt_id x).add_const a)
    simpa [Function.comp_def] using h⟩

theorem continuous_shiftC1 (v : SpatialC1) : Continuous (fun a ↦ shiftC1 a v) :=
  ((continuous_shift v.val.1).prodMk (continuous_shift v.val.2)).subtype_mk _

end MajdaGradientBlowup.Transport
