import MajdaGradientBlowup.Proofs.SobolevDatum
import MajdaGradientBlowup.Proofs.SobolevJets
import MajdaGradientBlowup.Proofs.SingleDatum
import MajdaGradientBlowup.Proofs.CompactSets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The hypotheses checked in the lemma following the quoted Theorem 6.9.
The datum and compact neighbourhood are exactly those chosen by the paper. -/

noncomputable section
open MajdaGradientBlowup Set MeasureTheory
open scoped ContDiff

namespace MajdaGradientBlowup.Proofs.PaperRoute

def packetInitialJet (ε : ℝ) : SobolevJets.Jets :=
  fun j _ x i ↦ iteratedDeriv j (fun y ↦ packetDatum ε y i) x

private theorem scalar_smooth (ε : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ packetDatum ε x i) :=
  contDiff_pi.mp (Datum.packetDatum_smooth ε) i

private theorem scalar_compact (ε : ℝ) (i : Fin 3) :
    HasCompactSupport (fun x ↦ packetDatum ε x i) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) isClosed_Icc
  intro x hx
  have hz : packetDatum ε x = 0 := by
    by_contra hn
    exact hx (SingleDatum.tsupport_subset ε (subset_closure hn))
  simp [hz]

private theorem compact_iterated (ε : ℝ) (i : Fin 3) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j (fun x ↦ packetDatum ε x i)) := by
  induction j with
  | zero => simpa using scalar_compact ε i
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem smooth_iterated (ε : ℝ) (i : Fin 3) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j (fun x ↦ packetDatum ε x i)) := by
  induction j with
  | zero => simpa using scalar_smooth ε i
  | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

/-- Hypothesis (ii) at any integer order, with the weak spatial derivatives used for
`H^k` in the energy. This is the inclusion C∞_c ⊂ H^k used in the manuscript. -/
theorem quoted69_initial_sobolev (ε : ℝ) (k : ℕ) :
    SobolevJets.WeakJetOn (fun _ ↦ packetDatum ε) (packetInitialJet ε) k ({0} : Set ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ x
    ext i
    simp [packetInitialJet]
  · intro _ _ j _ i
    change MemLp (iteratedDeriv j (fun x ↦ packetDatum ε x i)) 2 volume
    exact (smooth_iterated ε i j).continuous.memLp_of_hasCompactSupport
      (compact_iterated ε i j)
  · intro _ _ j _ i η hη hηc
    let d := iteratedDeriv j (fun x ↦ packetDatum ε x i)
    change (∫ x : ℝ, η x * iteratedDeriv (j+1) (fun y ↦ packetDatum ε y i) x) =
      -(∫ x : ℝ, deriv η x * d x)
    rw [iteratedDeriv_succ]
    change (∫ x : ℝ, η x * deriv d x) = -(∫ x : ℝ, deriv η x * d x)
    have hd : ContDiff ℝ ∞ d := smooth_iterated ε i j
    have h₁ : Integrable (η * deriv d) :=
      (hd.continuous_deriv (by simp)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hη.continuous hηc
    have h₂ : Integrable (deriv η * d) :=
      hd.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (hη.continuous_deriv (by simp)) hηc.deriv
    have h₃ : Integrable (η * d) :=
      hd.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hη.continuous hηc
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hη.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ (hd.differentiable (by simp) x).hasDerivAt) h₁ h₂ h₃

/-- The packet lies in the stated compact neighbourhood K, using the initial chart,
its fixed matrix R_* and the exact bound 16ε from the paper. -/
theorem quoted69_initial_interior {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1/3106368) :
    ∀ x, packetDatum ε x ∈ interior PaperFrozen.K := by
  intro x
  apply MajdaGradientBlowup.Proofs.StateSets.half_subset_interior
  rw [← PacketInitial.physical_initial]
  change Geometry.chart (Bounds.base.mulVec (PacketInitial.v₀ ε x)) ∈
    FinalConstruction.paperCompact (3/40)
  apply MajdaGradientBlowup.Proofs.StateSets.compact_iff.mpr
  change ‖Bounds.baseInv.mulVec
    (Geometry.chartEquiv.symm (Geometry.chartEquiv (Bounds.base.mulVec (PacketInitial.v₀ ε x))))‖ ≤ _
  rw [Equiv.symm_apply_apply, Bounds.base_cancel]
  exact (PacketInitial.v₀_bound hε.le x).trans (by linarith)

theorem quoted69_hypotheses {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1/3106368) (k : ℕ) :
    PaperFrozen.SymmetrizableOn univ flux ∧ ContDiff ℝ ∞ flux ∧
    HasCompactSupport (packetDatum ε) ∧
    SobolevJets.WeakJetOn (fun _ ↦ packetDatum ε) (packetInitialJet ε) k ({0} : Set ℝ) ∧
    IsCompact PaperFrozen.K ∧ ∀ x, packetDatum ε x ∈ interior PaperFrozen.K :=
  ⟨PaperFrozen.symmetrizable_flux, MajdaGradientBlowup.Geometry.analyticFlux_statement.of_le le_top,
    (SingleDatum.SP2 hε (hle.trans (by norm_num))).2.1, quoted69_initial_sobolev ε k,
    PaperFrozen.K_compact, quoted69_initial_interior hε hle⟩

end MajdaGradientBlowup.Proofs.PaperRoute
