import MajdaLi.PaperCompact
import MajdaLi.PaperSymmetrizer

/-! The frozen paper's finite-time bounded-C1 assertion and its concrete counterexample.
All derivatives, compact sets, and norms below are mathlib's actual analytic objects.
The original single-packet argument is in V10.PaperSP. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators

namespace MajdaLi.PaperFrozen

def jacobian {m : ℕ} (f : State m → State m) (z : State m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f z (Pi.single j 1) i

/-- H1 and H3 of the paper. Repeated real speeds are allowed in this universal assertion. -/
def SmoothLDOn {m : ℕ} (G : Set (State m)) (f : State m → State m) : Prop :=
  ∀ z ∈ G, ∃ O : Set (State m), IsOpen O ∧ z ∈ O ∧ O ⊆ G ∧
    ∃ (speed : Fin m → State m → ℝ) (r : Fin m → State m → State m),
      (∀ i, ContDiffOn ℝ ∞ (speed i) O ∧ ContDiffOn ℝ ∞ (r i) O) ∧
      ∀ w ∈ O, LinearIndependent ℝ (fun i ↦ r i w) ∧
        ∀ i, fderiv ℝ f w (r i w) = speed i w • r i w ∧
          fderiv ℝ (speed i) w (r i w) = 0

/-- Smooth symmetrizability, including the compact-uniform positivity in H2 explicitly. -/
def SymmetrizableOn {m : ℕ} (G : Set (State m)) (f : State m → State m) : Prop :=
  ∃ S : State m → Matrix (Fin m) (Fin m) ℝ,
    (∀ i j, ContDiffOn ℝ ∞ (fun z ↦ S z i j) G) ∧
    (∀ z ∈ G, (S z).PosDef ∧ (S z * jacobian f z).IsSymm) ∧
    ∀ K : Set (State m), IsCompact K → K ⊆ G →
      ∃ a : ℝ, 0 < a ∧ ∀ z ∈ K, ∀ v : State m,
        a * ‖v‖ ^ 2 ≤ dotProduct v ((S z).mulVec v)

/-- The finite-time C_b^1 strengthening, with the actual homogeneous conservation law.
The compact set is fixed throughout the whole half-open strip. Initial derivative uniform
continuity and uniform-local Sobolev membership are deliberately not assumed. -/
def StrongMajdaCb1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (G : Set (State m)), IsOpen G →
    ∀ f : State m → State m, ContDiffOn ℝ ∞ f G →
      SmoothLDOn G f → SymmetrizableOn G f →
      ∀ φ : ℝ → State m, DataClass φ →
        (∃ K₀ : Set (State m), IsCompact K₀ ∧ K₀ ⊆ G ∧ ∀ x, φ x ∈ K₀) →
        ∀ (u : Field m) (T₀ : ℝ), 0 < T₀ →
          Classical G f (fun _ ↦ 0) φ u T₀ →
          (∃ K : Set (State m), IsCompact K ∧ K ⊆ G ∧
            ∀ t ∈ Ico 0 T₀, ∀ x, u t x ∈ K) →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T₀, ∀ x, ‖deriv (u t) x‖ ≤ C

private theorem global_analytic_eigenframe :
    ∃ r : Fin 3 → V → V, (∀ i, ContDiff ℝ ω (r i)) ∧
      ∀ U, LinearIndependent ℝ (fun i ↦ r i U) ∧
        ∀ i, fderiv ℝ flux U (r i U) = speeds i • r i U := by
  let r : Fin 3 → V → V := fun i U ↦
    Geometry.rightColumn (Geometry.chartEquiv.symm U) i
  refine ⟨r, ?_, ?_⟩
  · intro i
    have hc : ContDiff ℝ ω (fun Y ↦ Geometry.rightColumn Y i) := by
      apply contDiff_pi.mpr
      intro j
      change ContDiff ℝ ω (fun Y ↦ ∑ l : Fin 3,
        (Geometry.coeff Y).J j l * (Geometry.coeff Y).Rhat l i)
      exact ContDiff.sum (fun l _ ↦ (Geometry.matrix_entries_analytic j l).1.mul
        (Geometry.matrix_entries_analytic l i).2.1)
    exact hc.comp Geometry.inverse_analytic
  · intro U
    obtain ⟨Y, rfl⟩ := Geometry.chart_bijective.surjective U
    have he (i) : r i (Geometry.chart Y) = Geometry.rightColumn Y i := by
      change Geometry.rightColumn (Geometry.chartEquiv.symm (Geometry.chartEquiv Y)) i = _
      rw [Geometry.chartEquiv.symm_apply_apply]
    simp_rw [he]
    exact ⟨Geometry.columns_independent Y, Geometry.column_eigen Y⟩

theorem smoothLD_flux : SmoothLDOn univ flux := by
  intro z _
  obtain ⟨r, hr, he⟩ := global_analytic_eigenframe
  refine ⟨univ, isOpen_univ, mem_univ z, subset_rfl,
    (fun i _ ↦ speeds i), r, ?_, ?_⟩
  · intro i
    exact ⟨contDiff_const.contDiffOn, ((hr i).of_le le_top).contDiffOn⟩
  · intro w _
    exact ⟨(he w).1, fun i ↦ ⟨(he w).2 i, by simp⟩⟩

theorem symmetrizable_flux : SymmetrizableOn univ flux := by
  refine ⟨Geometry.symmetrizer, ?_, ?_, ?_⟩
  · intro i j
    exact (Geometry.symmetrizer_statement.1 i j).contDiffOn
  · intro z _
    exact Geometry.symmetrizer_statement.2 z
  · intro K _ _
    obtain ⟨a, ha, hbound⟩ := PaperSymmetrizer.uniform_positive
    exact ⟨a, ha, fun z _ v ↦ hbound z v⟩

/-- The paper's actual compact K=Pi(R_* [-3/20,3/20]^3). -/
def K : Set V := FinalConstruction.paperCompact (3/20)

/-- The same half compact used to close the single-packet bootstrap. -/
def Khalf : Set V := FinalConstruction.paperCompact (3/40)

theorem K_compact : IsCompact K := PaperCompact.paperCompact_isCompact _

theorem Khalf_subset : Khalf ⊆ K := PaperCompact.paperCompact_mono (by norm_num)

end MajdaLi.PaperFrozen
