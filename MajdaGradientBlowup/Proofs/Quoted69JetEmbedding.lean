import MajdaGradientBlowup.Proofs.Quoted69Embedding
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The same one-dimensional Sobolev embedding at each higher order, as used
in the proof of the smoothness of a single packet. The (C_b^m) norm is
represented by the bounded-continuous profile of every derivative through
order (m). A time derivative taken in this space retains those spatial
derivative relations. -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

def boundedSpatialJetSubmodule (n : ℕ) : Submodule ℝ (Fin (n+1) → SpatialProfile) where
  carrier := {p | ∀ (i : Fin n) x, HasDerivAt (p i.castSucc) (p i.succ x) x}
  zero_mem' := by
    intro i x
    simp
  add_mem' := by
    intro p q hp hq i x
    exact (hp i x).add (hq i x)
  smul_mem' := by
    intro c p hp i x
    exact (hp i x).const_smul c

abbrev BoundedSpatialJet (n : ℕ) := ↥(boundedSpatialJetSubmodule n)

def jetProjection {n : ℕ} (i : Fin (n+1)) : BoundedSpatialJet n →L[ℝ] SpatialProfile :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ SpatialProfile) i).comp
    (boundedSpatialJetSubmodule n).subtypeL

@[simp] theorem jetProjection_get {n : ℕ} (i : Fin (n+1)) (p : BoundedSpatialJet n) :
    jetProjection i p = p.val i := rfl

theorem jetProjection_spatial {n j : ℕ} (p : BoundedSpatialJet n) (hj : j < n) (x : ℝ) :
    HasDerivAt (jetProjection ⟨j,by omega⟩ p)
      (jetProjection ⟨j+1,by omega⟩ p x) x :=
  p.property ⟨j,hj⟩ x

theorem jetProjection_iterated {n : ℕ} (p : BoundedSpatialJet n) (j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (jetProjection 0 p) = jetProjection ⟨j,Nat.lt_succ_of_le hj⟩ p := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext x
    exact (jetProjection_spatial p (j := j) (by omega) x).deriv

theorem smooth_spatial_profile {n : ℕ} (p : BoundedSpatialJet n) :
    ContDiff ℝ (n : ℕ∞ω) (jetProjection 0 p) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  refine ⟨fun j hj ↦ ?_, fun j hj x ↦ ?_⟩
  · rw [jetProjection_iterated p j hj]
    exact (jetProjection _ p).continuous
  · rw [jetProjection_iterated p j hj.le]
    exact (jetProjection_spatial p hj x).differentiableAt

/-- (C_tC_b^{k-1}) and (C_t^1 C_b^{k-2}), both for the same physical
representative. These are the two time-regularity consequences of the
manuscript's continuous embedding. -/
structure EmbeddedSobolevOrder (u : Field 3) (τ : ℝ) (k : ℕ) where
  spatial : ℝ → BoundedSpatialJet (k-1)
  time : ℝ → BoundedSpatialJet (k-2)
  spatial_continuous : ContinuousOn spatial (Ico 0 τ)
  time_c1 : ContDiffOn ℝ 1 time (Ico 0 τ)
  spatial_value : ∀ t ∈ Ico 0 τ, ∀ x, jetProjection 0 (spatial t) x = u t x
  time_value : ∀ t ∈ Ico 0 τ, ∀ x, jetProjection 0 (time t) x = u t x

/-- The (H^k hookrightarrow C_b^{k-1}) and (H^{k-1}hookrightarrow C_b^{k-2})
embedding used in the paper, expressed for the two time curves that occur
in the quoted regularity. This is an explicit citation. -/
def QuotedEmbeddingOrder : Prop :=
  ∀ (u : Field 3) (J : SobolevJets.Jets) (τ : ℝ) (k : ℕ), 0 < τ → 3 ≤ k →
    ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (Window τ) →
    SobolevJets.WeakJetOn u J k (Ico 0 τ) →
    SobolevJets.TimeRegularOn J k (Ico 0 τ) →
    Nonempty (EmbeddedSobolevOrder u τ k)

theorem EmbeddedSobolevOrder.slice {u : Field 3} {τ : ℝ} {k : ℕ}
    (E : EmbeddedSobolevOrder u τ k) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    ContDiff ℝ (k-1 : ℕ) (u t) := by
  have h : (⇑(jetProjection 0 (E.spatial t))) = u t := funext (E.spatial_value t ht)
  rw [← h]
  exact smooth_spatial_profile (E.spatial t)

def EmbeddedSobolevOrder.toH3 {u : Field 3} {τ : ℝ} {k : ℕ}
    (E : EmbeddedSobolevOrder u τ k) (hk : 3 ≤ k) : EmbeddedH3 u τ where
  value t := jetProjection 0 (E.time t)
  first t := jetProjection ⟨1,by omega⟩ (E.time t)
  second t := jetProjection ⟨2,by omega⟩ (E.spatial t)
  valueTime := by
    change ContDiffOn ℝ 1 (⇑(jetProjection (n := k-2) 0) ∘ E.time) (Ico 0 τ)
    exact (jetProjection (n := k-2) 0).contDiff.comp_contDiffOn E.time_c1
  firstTime := by
    let i : Fin (k-2+1) := ⟨1,by omega⟩
    change ContDiffOn ℝ 1 (⇑(jetProjection i) ∘ E.time) (Ico 0 τ)
    exact (jetProjection i).contDiff.comp_contDiffOn E.time_c1
  secondTime := (jetProjection ⟨2,by omega⟩).continuous.comp_continuousOn E.spatial_continuous
  value_get := E.time_value
  spatial_first t _ x := jetProjection_spatial (E.time t) (j := 0) (by omega) x
  spatial_second t ht x := by
    have hsame : (⇑(jetProjection 0 (E.time t))) = (⇑(jetProjection 0 (E.spatial t))) :=
      funext (fun y ↦ (E.time_value t ht y).trans (E.spatial_value t ht y).symm)
    have htrue (y : ℝ) :
        jetProjection ⟨1,by omega⟩ (E.time t) y =
          jetProjection ⟨1,by omega⟩ (E.spatial t) y := by
      calc
        _ = deriv (jetProjection 0 (E.time t)) y :=
          (jetProjection_spatial (E.time t) (j := 0) (by omega) y).deriv.symm
        _ = deriv (jetProjection 0 (E.spatial t)) y := congrArg (fun f ↦ deriv f y) hsame
        _ = _ := (jetProjection_spatial (E.spatial t) (j := 0) (by omega) y).deriv
    exact (jetProjection_spatial (E.spatial t) (j := 1) (by omega) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall htrue)

theorem embeddingH3_of_embeddingOrder (h : QuotedEmbeddingOrder) : QuotedEmbeddingH3 := by
  intro u J τ hτ hc hJ ht
  obtain ⟨E⟩ := h u J τ 3 hτ (by decide) hc hJ ht
  exact ⟨E.toH3 (le_refl _)⟩

end MajdaGradientBlowup.Proofs.PaperRoute
