import MajdaGradientBlowup.Proofs.Quoted69Data

/-! The proposition of Theorem 6.9 and its instantiation on the actual flux,
symmetrizer, compact set, and datum. The paper's proof of the four auxiliary
conclusions constructs this proposition in Sobolev69Theorem. -/

noncomputable section
open MajdaGradientBlowup Set
open scoped ContDiff Topology BigOperators

namespace MajdaGradientBlowup.Proofs.PaperRoute

abbrev CoeffField (m : ℕ) := State m → Matrix (Fin m) (Fin m) ℝ

def lifetime (tmax : WithTop ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < tmax}

def quasilinearSobolevOn {m : ℕ} (G : Set (State m)) (A : CoeffField m) (φ : ℝ → State m)
    (u : Field m) (J : SobolevJets.JetFamily m) (k : ℕ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z.1 z.2) (I ×ˢ univ) ∧ (∀ x, u 0 x = φ x) ∧
  (∀ t ∈ I, ∀ x, u t x ∈ G ∧ HasDerivWithinAt (fun s ↦ u s x)
    (-(A (u t x)).mulVec (deriv (u t) x)) I t) ∧
  SobolevJets.WeakJetFamilyOn u J k I ∧ SobolevJets.TimeRegularFamilyOn J k I

def SobolevLifetime {m : ℕ} (G : Set (State m)) (A : CoeffField m) (φ : ℝ → State m)
    (u : Field m) (J : SobolevJets.JetFamily m) (k : ℕ) (tmax : WithTop ℝ) : Prop :=
  quasilinearSobolevOn G A φ u J k (lifetime tmax)

def normHk {m : ℕ} (J : SobolevJets.JetFamily m) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (SobolevJets.squaredNormOfFamily J k t)

theorem square_normHk {m : ℕ} (J : SobolevJets.JetFamily m) (k : ℕ) (t : ℝ) :
    normHk J k t ^ 2 = SobolevJets.squaredNormOfFamily J k t := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun j _ ↦
    MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

structure Quoted69Conclusion {m : ℕ} (G K : Set (State m)) (A S : CoeffField m)
    (k : ℕ) (φ : ℝ → State m) (T₁ a b C : ℝ) where
  u : Field m
  J : SobolevJets.JetFamily m
  Tstar : WithTop ℝ
  local_pos : 0 < T₁
  in_lifetime : (T₁ : WithTop ℝ) < Tstar
  local_solution : quasilinearSobolevOn G A φ u J k (Icc 0 T₁)
  local_range : ∀ t ∈ Icc 0 T₁, ∀ x, u t x ∈ K
  local_unique : ∀ v N, quasilinearSobolevOn G A φ v N k (Icc 0 T₁) →
    ∀ t ∈ Icc 0 T₁, ∀ x, v t x = u t x
  maximal_solution : SobolevLifetime G A φ u J k Tstar
  maximal : ∀ (Tnext : WithTop ℝ), Tstar < Tnext → ∀ v N,
    SobolevLifetime G A φ v N k Tnext →
    ¬ (∀ t ∈ lifetime Tstar, ∀ x, v t x = u t x)
  continuation : ∀ T : ℝ, Tstar = (T : WithTop ℝ) →
    (∀ B : ℝ, ∀ τ ∈ Ico 0 T, ∃ t ∈ Ioo τ T, B < normHk J k t) ∨
    (∀ K₁ : Set (State m), IsCompact K₁ → K₁ ⊆ G → ∀ τ ∈ Ico 0 T,
      ∃ t ∈ Ioo τ T, ∃ x, u t x ∉ K₁)
  energy_inequality : ∀ I : Set ℝ, OrdConnected I → I ⊆ lifetime Tstar →
    (∀ t ∈ I, ∀ x, u t x ∈ K) →
    (∃ B : ℝ, ∀ t ∈ I, ∀ x y,
      ‖deriv (u t) x‖ + ‖derivWithin (fun s ↦ u s y) (Ici 0) t‖ ≤ B) →
    ∀ t ∈ I, ∃ d, HasDerivWithinAt (SobolevJets.energyWith S u J k) d (Ici 0) t ∧
      d ≤ C * (1 + (⨆ x : ℝ, ‖deriv (u t) x‖) +
          (⨆ x : ℝ, ‖derivWithin (fun s ↦ u s x) (Ici 0) t‖))^2 *
        (1 + SobolevJets.energyWith S u J k t)
  energy_comparison : ∀ t ∈ lifetime Tstar, (∀ x, u t x ∈ K) →
    a * normHk J k t ^ 2 ≤ SobolevJets.energyWith S u J k t ∧
    SobolevJets.energyWith S u J k t ≤ b * normHk J k t ^ 2

def smoothCoefficientsOn {m : ℕ} (A : CoeffField m) (G : Set (State m)) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun U ↦ A U i j) G

/-- The local time is chosen for each admissible datum. The function `φ` is
the continuous Sobolev representative used in the pointwise datum. -/
def QuotedTheorem69 : Prop :=
  ∀ (m : ℕ) (G : Set (State m)) (A S : CoeffField m), IsOpen G →
    smoothCoefficientsOn A G → smoothCoefficientsOn S G →
    (∀ U ∈ G, (S U).PosDef ∧ (S U * A U).IsSymm) →
    ∀ (K : Set (State m)), IsCompact K → K ⊆ G →
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ k : ℕ, 2 ≤ k →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (φ : ℝ → State m) (J₀ : SobolevJets.JetFamily m),
            HasCompactSupport φ → Continuous φ →
            SobolevJets.WeakJetFamilyOn (fun _ ↦ φ) J₀ k ({0} : Set ℝ) →
            (∀ x, φ x ∈ interior K) →
            ∃ T₁ : ℝ, Nonempty (Quoted69Conclusion G K A S k φ T₁ a b C)

private theorem smooth_jacobian : smoothCoefficientsOn (jacMatrix flux) univ := by
  intro i j
  have hs : ContDiff ℝ ∞ flux := Geometry.analyticFlux_statement.of_le le_top
  have hD : ContDiff ℝ ∞ (fderiv ℝ flux) := hs.fderiv_right (by simp)
  have hE : ContDiff ℝ ∞ (fun U ↦ fderiv ℝ flux U (Pi.single j 1)) :=
    hD.clm_apply contDiff_const
  exact (contDiff_pi.mp hE i).contDiffOn

/-- The actual instantiation written after the citation, with the same flux derivative,
symmetrizer, compact K and initial datum. The existence statement remains conditional on
the quoted theorem. -/
theorem invoke_quoted69 (quoted : QuotedTheorem69) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ 1/3106368) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b C T₁ : ℝ, 0 < a ∧ a ≤ b ∧ 0 ≤ C ∧
      Nonempty (Quoted69Conclusion univ PaperFrozen.K (jacMatrix flux) Geometry.symmetrizer
        k (packetDatum ε) T₁ a b C) := by
  obtain ⟨a,b,ha,hab,hk'⟩ := quoted 3 univ (jacMatrix flux) Geometry.symmetrizer isOpen_univ
    smooth_jacobian (fun i j ↦ (Geometry.symmetrizer_statement.1 i j).contDiffOn)
    (fun U _ ↦ Geometry.symmetrizer_statement.2 U)
    PaperFrozen.K PaperFrozen.K_compact (subset_univ _)
  obtain ⟨C,hC,atDatum⟩ := hk' k hk
  have h := quoted69_hypotheses hε hsmall k
  obtain ⟨T₁,hQ⟩ :=
    atDatum (packetDatum ε) (packetInitialJet ε) h.2.2.1
      (Datum.packetDatum_smooth ε).continuous h.2.2.2.1 h.2.2.2.2.2
  exact ⟨a,b,C,T₁,ha,hab,hC,hQ⟩

/-- The contained branch stated immediately after (CT) in Theorem 6.9. -/
theorem contained_continuation_from_quote {m : ℕ} {G K K₁ : Set (State m)}
    {A S : CoeffField m} {k : ℕ} {φ : ℝ → State m} {T₁ a b C T : ℝ}
    (Q : Quoted69Conclusion G K A S k φ T₁ a b C) (hT : Q.Tstar = (T : WithTop ℝ))
    (hcompact : IsCompact K₁) (hsub : K₁ ⊆ G)
    (hrange : ∀ t ∈ Ico 0 T, ∀ x, Q.u t x ∈ K₁) :
    ∀ B : ℝ, ∀ τ ∈ Ico 0 T, ∃ t ∈ Ioo τ T, B < normHk Q.J k t := by
  rcases Q.continuation T hT with h | h
  · exact h
  have hpos : 0 < T := by
    have hlt := Q.in_lifetime
    rw [hT, WithTop.coe_lt_coe] at hlt
    exact Q.local_pos.trans hlt
  obtain ⟨t, ht, x, hx⟩ := h K₁ hcompact hsub 0 ⟨le_rfl, hpos⟩
  exact (hx (hrange t ⟨ht.1.le, ht.2⟩ x)).elim

/-- (EQ) in the squared weak-derivative norm used by the `SP1` Grönwall step. -/
theorem comparison_from_quote {m : ℕ} {G K : Set (State m)} {A S : CoeffField m}
    {k : ℕ} {φ : ℝ → State m} {T₁ a b C t : ℝ}
    (Q : Quoted69Conclusion G K A S k φ T₁ a b C) (ht : t ∈ lifetime Q.Tstar)
    (hrange : ∀ x, Q.u t x ∈ K) :
    a * SobolevJets.squaredNormOfFamily Q.J k t ≤ SobolevJets.energyWith S Q.u Q.J k t ∧
      SobolevJets.energyWith S Q.u Q.J k t ≤ b * SobolevJets.squaredNormOfFamily Q.J k t := by
  simpa only [square_normHk] using Q.energy_comparison t ht hrange

end MajdaGradientBlowup.Proofs.PaperRoute
