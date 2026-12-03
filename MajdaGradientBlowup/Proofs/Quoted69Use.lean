import MajdaGradientBlowup.Proofs.QuotedTheorem69
import MajdaGradientBlowup.Proofs.Statement

/-! The physical solution and lifespan provided by the citation, before the
paper's bootstrap. The finite and infinite cases of T* are kept distinct. -/

noncomputable section
open MajdaGradientBlowup Set
open scoped ContDiff

namespace MajdaGradientBlowup.Proofs.PaperRoute

theorem quoted69_conservative {ε : ℝ} {u : Field 3} {J : SobolevJets.Jets}
    {k : ℕ} {I : Set ℝ}
    (h : quasilinearSobolevOn univ (jacMatrix flux) (packetDatum ε) u J k I) :
    C1SolutionOn univ flux (packetDatum ε) u I := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro t ht x
  refine ⟨trivial, ?_⟩
  have hs : ContDiffOn ℝ 1 (u t) univ :=
    h.1.comp (show ContDiffOn ℝ 1 (fun x : ℝ ↦ (t,x)) univ by fun_prop)
      (fun _ _ ↦ ⟨ht,trivial⟩)
  have hx := ((contDiffOn_univ.mp hs).differentiable (by simp) x).hasDerivAt
  have hF := (Geometry.analyticFlux_statement.differentiable (by simp) (u t x)).hasFDerivAt
  have chain := (hF.comp_hasDerivAt x hx).deriv
  change deriv (fun y ↦ flux (u t y)) x = fderiv ℝ flux (u t x) (deriv (u t) x) at chain
  have mat : (jacMatrix flux (u t x)).mulVec (deriv (u t) x) =
      fderiv ℝ flux (u t x) (deriv (u t) x) :=
    (fderiv ℝ flux (u t x)).toLinearMap.toMatrix'_mulVec (deriv (u t) x)
  have heq := mat.trans chain.symm
  simpa only [heq] using (h.2.2.1 t ht x).2

private theorem finite_window_before_bootstrap {Tstar : WithTop ℝ} {S : ℝ}
    (hTstar : (0 : WithTop ℝ) < Tstar) (hS : 0 ≤ S) :
    ∃ τ : ℝ, 0 < τ ∧ Ico 0 τ ⊆ lifetime Tstar ∧
      (τ ≤ S → Tstar = (τ : WithTop ℝ)) := by
  cases Tstar using WithTop.recTopCoe with
  | top =>
    refine ⟨S+1, by linarith, ?_, fun h ↦ (by linarith : False).elim⟩
    intro t ht
    exact ⟨ht.1, WithTop.coe_lt_top t⟩
  | coe τ =>
    refine ⟨τ, ?_, ?_, fun _ ↦ rfl⟩
    · change ((0 : ℝ) : WithTop ℝ) < (τ : WithTop ℝ) at hTstar
      exact WithTop.coe_lt_coe.mp hTstar
    · intro t ht
      exact ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩

theorem quoted69_physical_lifespan {ε a b C T₁ S : ℝ} {k : ℕ}
    (Q : Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux)
      Geometry.symmetrizer k (packetDatum ε) T₁ a b C) (hS : 0 ≤ S) :
    ∃ τ : ℝ, 0 < τ ∧ Ico 0 τ ⊆ lifetime Q.Tstar ∧
      (τ ≤ S → Q.Tstar = (τ : WithTop ℝ)) ∧
      C1SolutionOn univ flux (packetDatum ε) Q.u (Ico 0 τ) ∧
      SobolevJets.WeakJetOn Q.u Q.J k (Ico 0 τ) ∧
      SobolevJets.TimeRegularOn Q.J k (Ico 0 τ) := by
  have hzero : (0 : WithTop ℝ) < (T₁ : WithTop ℝ) := WithTop.coe_lt_coe.mpr Q.local_pos
  obtain ⟨τ,hτ,hsub,hfinite⟩ := finite_window_before_bootstrap (hzero.trans Q.in_lifetime) hS
  have h := Q.maximal_solution
  change quasilinearSobolevOn univ (jacMatrix flux) (packetDatum ε) Q.u Q.J k
    (lifetime Q.Tstar) at h
  refine ⟨τ,hτ,hsub,hfinite,(quoted69_conservative h).restrict hsub,?_,?_⟩
  · have w := h.2.2.2.1
    exact ⟨fun t ht ↦ w.1 t (hsub ht), fun t ht ↦ w.2.1 t (hsub ht),
      fun t ht ↦ w.2.2 t (hsub ht)⟩
  · have w := h.2.2.2.2
    exact ⟨fun j hj i ↦ (w.1 j hj i).mono hsub, fun j hj i ↦ (w.2 j hj i).mono hsub⟩

end MajdaGradientBlowup.Proofs.PaperRoute
