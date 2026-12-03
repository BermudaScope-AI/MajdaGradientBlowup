import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace MajdaGradientBlowup

abbrev State (m : ℕ) := Fin m → ℝ
abbrev V := State 3
abbrev Field (m : ℕ) := ℝ → ℝ → State m

/-- The norm on finite real-valued Pi types is the maximum norm. -/
def DataClass {m} (φ : ℝ → State m) : Prop :=
  ContDiff ℝ 1 φ ∧ ∃ B : ℝ, ∀ x, ‖φ x‖ + ‖deriv φ x‖ ≤ B

/-- The smooth local eigenfields of the physical flux Jacobian, with Li's condition (9). -/
def StrictLDOn {m} (G : Set (State m)) (f : State m → State m) : Prop :=
  ∀ z ∈ G, ∃ O : Set (State m), IsOpen O ∧ z ∈ O ∧ O ⊆ G ∧
    ∃ (speed : Fin m → State m → ℝ) (r : Fin m → State m → State m),
      (∀ i, ContDiffOn ℝ 1 (speed i) O ∧ ContDiffOn ℝ 1 (r i) O) ∧
      ∀ w ∈ O, StrictMono (fun i ↦ speed i w) ∧ LinearIndependent ℝ (fun i ↦ r i w) ∧
        ∀ i, fderiv ℝ f w (r i w) = speed i w • r i w ∧ fderiv ℝ (speed i) w (r i w) = 0

def Window (τ : ℝ) : Set (ℝ × ℝ) := Ico 0 τ ×ˢ univ

/-- A single solution on its existing time interval. The PDE is in conservation form.
The right time derivative is used at t=0. -/
def Classical {m} (G : Set (State m)) (f g : State m → State m) (φ : ℝ → State m)
    (u : Field m) (τ : ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z.1 z.2) (Window τ) ∧
  (∀ x, u 0 x = φ x) ∧
  (∀ t ∈ Ico 0 τ, ∀ x, u t x ∈ G ∧
    HasDerivWithinAt (fun s ↦ u s x) (g (u t x) - deriv (fun y ↦ f (u t y)) x) (Ici 0) t) ∧
  ∀ T ∈ Ioo 0 τ, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
    ‖u t x‖ + ‖deriv (u t) x‖ ≤ B

/-- Li's strip-independent constant. The observation time T0 and the available lifespan τ
are separate; one never assumes existence up to T0 in the universal statement. -/
def StripBound {m} (field : Field m) (τ T0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Ioo 0 (min τ T0), ∀ t ∈ Icc 0 T, ∀ x, ‖field t x‖ ≤ C

def LiStrong : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (G : Set (State m)), IsOpen G →
    ∀ (f g : State m → State m), ContDiffOn ℝ ∞ f G → ContDiffOn ℝ ∞ g G →
    StrictLDOn G f → ∀ (φ : ℝ → State m), DataClass φ →
    ∀ (u : Field m) (τ T0 : ℝ), 0 < τ → 0 < T0 → Classical G f g φ u τ →
    StripBound u τ T0 → StripBound (fun t x ↦ deriv (u t) x) τ T0

def H (s : ℝ) := 4*s + Real.log (Real.cosh s)
def P (s : ℝ) := Real.log (Real.cosh s)
def X (ψ y : ℝ) := H ψ + P (ψ+y) + P (ψ-y)
def chart (Y : V) : V := ![X (Y 0) (Y 1), Y 1, Y 2]
def psi (U : V) : ℝ := Function.invFun (fun q ↦ X q (U 1)) (U 0)
def flux (U : V) : V :=
  let q := psi U
  ![U 2 + P (q + U 1) - P (q - U 1), q, H q]

def bump (a : ℝ) : ℝ := if 0 < a then Real.exp (-a⁻¹) else 0
def cutoff (x : ℝ) : ℝ :=
  let s := (3 - |x|)/2
  bump s / (bump s + bump (1-s))

def packetDatum (ε x : ℝ) : V :=
  let a := 16*ε*cutoff x*Real.sin (x/ε)
  let b := 16*ε*cutoff x*Real.sin (2*x/ε)
  let y := -(2*a+b)/4
  ![2*P y, y, -(2*a)]

/-- Natural index zero denotes the first packet, centered at 20. -/
def scale (n : ℕ) : ℝ := (n+1:ℝ)/(n+2:ℝ)
def freqParam (n : ℕ) : ℝ := (1 / 3106368 : ℝ) * ((n+2 : ℝ)⁻¹)^326402
def center (n : ℕ) : ℝ := 20*(n+1:ℝ)
def datum (x : ℝ) : V :=
  ∑' n : ℕ, packetDatum (freqParam n) (scale n * (x-center n))

def speeds : Fin 3 → ℝ := ![-1,0,1]
def jacMatrix (f : V → V) (z : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f z (Pi.single j 1) i

/-- The existence assertion to be constructed, with the explicit physical flux and datum fixed. -/
structure Witness : Prop where
  analyticFlux : ContDiff ℝ ω flux
  inverseChart : ∀ U : V, X (psi U) (U 1) = U 0
  strictLD : StrictLDOn univ flux
  constantSpectrum : ∀ z : V, ∃ r : Fin 3 → V, LinearIndependent ℝ r ∧
    ∀ i, fderiv ℝ flux z (r i) = speeds i • r i
  symmetrizer : ∃ S : V → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, ContDiff ℝ ∞ (fun z ↦ S z i j)) ∧ ∀ z,
    (S z).PosDef ∧ (S z * jacMatrix flux z).IsSymm
  smoothDatum : ContDiff ℝ ∞ datum
  dataClass : DataClass datum
  datumGradient : ∀ x, ‖deriv datum x‖ ≤ 64
  nonUniform : ¬ UniformContinuous (deriv datum)
  solution : ∃ u : Field 3, Classical univ flux (fun _ ↦ 0) datum u 1 ∧
    (∃ K : Set V, IsCompact K ∧ ∀ t ∈ Ico 0 1, ∀ x, u t x ∈ K) ∧
    StripBound u 1 1 ∧
    (∀ t ∈ Ico 0 1, ∀ x, ‖deriv (u t) x‖ ≤ 768/(1-t)) ∧
    (∀ t ∈ Ico 0 1, ∀ B : ℝ, B < (32/(1-t)-1)/6 → ∃ x, B < ‖deriv (u t) x‖)

/-- The final deliverable is a proof of this proposition, with no premises. -/
def FinalTarget : Prop := Witness ∧ ¬ LiStrong

/-- The pointwise lower estimate of the witness defeats every proposed strip constant,
with the flux, datum, solution and terminal time all fixed. -/
theorem witness_refutes (w : Witness) : ¬ LiStrong := by
  intro h
  rcases w.solution with ⟨u, hu, _, hstate, _, hlo⟩
  have hf : ContDiffOn ℝ ∞ flux univ := (w.analyticFlux.of_le le_top).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun _ : V ↦ (0 : V)) univ := contDiff_const.contDiffOn
  obtain ⟨C, hC, hbound⟩ :=
    h 3 (by decide) univ isOpen_univ flux _ hf hg w.strictLD datum w.dataClass u 1 1
      zero_lt_one zero_lt_one hu hstate
  let t : ℝ := C/(C+1)
  have hp : 0 < C+1 := by linarith
  have ht : 0 < t := div_pos hC hp
  have ht' : t < 1 := (div_lt_one hp).2 (by linarith)
  have hone : (1-t)*(C+1)=1 := by dsimp [t]; field_simp; ring
  have hdiv : 32/(1-t)=32*(C+1) := by
    apply (div_eq_iff (by linarith : 1-t ≠ 0)).2
    nlinarith [hone]
  obtain ⟨x, hx⟩ := hlo t ⟨ht.le, ht'⟩ C (by rw [hdiv]; linarith)
  exact (not_lt_of_ge (hbound t ⟨ht, by simpa using ht'⟩ t ⟨ht.le, le_rfl⟩ x)) hx

theorem finalTarget_iff_witness : FinalTarget ↔ Witness :=
  ⟨And.left, fun w ↦ ⟨w, witness_refutes w⟩⟩

end MajdaGradientBlowup
