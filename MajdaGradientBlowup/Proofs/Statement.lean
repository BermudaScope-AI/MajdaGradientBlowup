import MajdaGradientBlowup.PaperStatement

/-! The finite terminal time and solution class of v10, Proposition 2.2.
A total function represents a field on a strip. Every equation and comparison below is restricted
to that strip. The closed-strip version uses the one-sided derivative at both time endpoints. -/

noncomputable section

open Set Filter MajdaGradientBlowup
open scoped Topology ContDiff

namespace MajdaGradientBlowup.Proofs

/-- The paper's classical homogeneous conservation law with prescribed initial data. -/
def C1SolutionOn {m : ℕ} (G : Set (State m)) (f : State m → State m)
    (φ : ℝ → State m) (u : Field m) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z.1 z.2) (I ×ˢ univ) ∧
    (∀ x, u 0 x = φ x) ∧
    ∀ t ∈ I, ∀ x, u t x ∈ G ∧
      HasDerivWithinAt (fun s ↦ u s x) (-deriv (fun y ↦ f (u t y)) x) I t

/-- A field on a longer strip restricts to the same PDE on a shorter one. -/
theorem C1SolutionOn.restrict {m G f φ u} {I J : Set ℝ} (hIJ : J ⊆ I)
    (h : C1SolutionOn (m := m) G f φ u I) : C1SolutionOn G f φ u J := by
  refine ⟨h.1.mono (fun z hz ↦ ⟨hIJ hz.1, hz.2⟩), h.2.1, ?_⟩
  intro t ht x
  exact ⟨(h.2.2 t (hIJ ht) x).1, ((h.2.2 t (hIJ ht) x).2).mono hIJ⟩

/-- (c) in Theorem 3.1. This is a separate conclusion, not a premise of Proposition 2.2. -/
def ProperStripBounds {m : ℕ} (u : Field m) (T₀ : ℝ) : Prop :=
  ∀ T ∈ Ico 0 T₀, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ + ‖deriv (u t) x‖ ≤ B

def FixedRange {m : ℕ} (G : Set (State m)) (u : Field m) (I : Set ℝ) : Prop :=
  ∃ K : Set (State m), IsCompact K ∧ K ⊆ G ∧ ∀ t ∈ I, ∀ x, u t x ∈ K

def UniformGradient {m : ℕ} (u : Field m) (I : Set ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ I, ∀ x, ‖deriv (u t) x‖ ≤ C

/-- H1 and H3 as stated. Smoothness is imposed on the local eigenframe. We ask
for differentiability where the displayed gradient of the speed is used, and explicitly allow
repeated speeds. No separate smoothness assumption on the eigenvalues is needed. -/
def H1H3 {m : ℕ} (G : Set (State m)) (f : State m → State m) : Prop :=
  ∀ z ∈ G, ∃ O : Set (State m), IsOpen O ∧ z ∈ O ∧ O ⊆ G ∧
    ∃ (speed : Fin m → State m → ℝ) (r : Fin m → State m → State m),
      (∀ i, ContDiffOn ℝ ∞ (r i) O) ∧
      ∀ w ∈ O, LinearIndependent ℝ (fun i ↦ r i w) ∧
        ∀ i, fderiv ℝ f w (r i w) = speed i w • r i w ∧
          DifferentiableAt ℝ (speed i) w ∧ fderiv ℝ (speed i) w (r i w) = 0

theorem H1H3_of_smooth {m : ℕ} {G : Set (State m)} {f : State m → State m}
    (h : PaperFrozen.SmoothLDOn G f) : H1H3 G f := by
  intro z hz
  obtain ⟨O,ho,hz,hOG,sp,r,hs,he⟩ := h z hz
  refine ⟨O,ho,hz,hOG,sp,r,fun i ↦ (hs i).2,fun w hw ↦ ⟨(he w hw).1,fun i ↦ ?_⟩⟩
  exact ⟨((he w hw).2 i).1,
    (((hs i).1 w hw).contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp),((he w hw).2 i).2⟩

/-- Proposition 2.2: smooth conservative flux, H1--H3, C_b^1 data, fixed compact
initial and solution ranges, and a finite positive horizon. -/
def Proposition22 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (G : Set (State m)), IsOpen G →
    ∀ f : State m → State m, ContDiffOn ℝ ∞ f G →
      H1H3 G f → PaperFrozen.SymmetrizableOn G f →
      ∀ φ : ℝ → State m, DataClass φ →
        (∃ K₀ : Set (State m), IsCompact K₀ ∧ K₀ ⊆ G ∧ ∀ x, φ x ∈ K₀) →
        ∀ T₀ : ℝ, 0 < T₀ → ∀ u : Field m,
          C1SolutionOn G f φ u (Ico 0 T₀) →
          FixedRange G u (Ico 0 T₀) → UniformGradient u (Ico 0 T₀)

theorem fromPacketClass {m G f φ u τ}
    (h : MajdaGradientBlowup.Classical (m := m) G f (fun _ ↦ 0) φ u τ) :
    C1SolutionOn G f φ u (Ico 0 τ) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro t ht x
  refine ⟨(h.2.2.1 t ht x).1, ?_⟩
  simpa only [zero_sub] using ((h.2.2.1 t ht x).2.mono (fun a ha ↦ ha.1 : Ico 0 τ ⊆ Ici 0))

end MajdaGradientBlowup.Proofs
