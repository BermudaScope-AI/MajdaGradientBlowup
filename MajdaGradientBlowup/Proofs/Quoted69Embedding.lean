import MajdaGradientBlowup.Proofs.Quoted69Use
import MajdaGradientBlowup.Proofs.RegularPacket
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The (C_b^2) and (C_b^1) time regularity invoked in the proof of Lemma
6.10 and in Remark 6.23. The one-dimensional Sobolev embedding is expressed
as an explicit citation. This file derives its pointwise consequences used
by the paper from that input and the same conservative equation. -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

abbrev SpatialProfile := ℝ →ᵇ MajdaGradientBlowup.V

/-- The bounded-continuous components of
`C_t C_b² ∩ C_t¹ C_b¹` for the continuous representative `u`. -/
structure EmbeddedH3 (u : Field 3) (τ : ℝ) where
  value : ℝ → SpatialProfile
  first : ℝ → SpatialProfile
  second : ℝ → SpatialProfile
  valueTime : ContDiffOn ℝ 1 value (Ico 0 τ)
  firstTime : ContDiffOn ℝ 1 first (Ico 0 τ)
  secondTime : ContinuousOn second (Ico 0 τ)
  value_get : ∀ t ∈ Ico 0 τ, ∀ x, value t x = u t x
  spatial_first : ∀ t ∈ Ico 0 τ, ∀ x, HasDerivAt (value t) (first t x) x
  spatial_second : ∀ t ∈ Ico 0 τ, ∀ x, HasDerivAt (first t) (second t x) x

/-- The application of the one-dimensional Sobolev embedding in the manuscript:
`C_t H³ ∩ C_t¹ H²` gives `C_t C_b² ∩ C_t¹ C_b¹`. The representative in
`u` is the same continuous one as used in the cited local theory. -/
def QuotedEmbeddingH3 : Prop :=
  ∀ (u : Field 3) (J : SobolevJets.Jets) (τ : ℝ), 0 < τ →
    ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (Window τ) →
    SobolevJets.WeakJetOn u J 3 (Ico 0 τ) →
    SobolevJets.TimeRegularOn J 3 (Ico 0 τ) →
    Nonempty (EmbeddedH3 u τ)

private theorem interior_mem_lifetime {τ t : ℝ} (ht : t ∈ Ioo 0 τ) :
    Ico 0 τ ∈ 𝓝 t :=
  mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self

private theorem spatial_evaluation_continuous {τ : ℝ} {f : ℝ → SpatialProfile}
    (h : ContinuousOn f (Ico 0 τ)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (domain τ) :=
  ContinuousEval.continuous_eval.comp_continuousOn
    ((h.comp continuous_fst.continuousOn
      (fun _ hz ↦ Ioo_subset_Ico_self hz.1)).prodMk continuous_snd.continuousOn)

def span (v : MajdaGradientBlowup.V) : ℝ →L[ℝ] MajdaGradientBlowup.V :=
  ContinuousLinearMap.toSpanSingleton ℝ v

def partialMap (dt dx : Field 3) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] MajdaGradientBlowup.V :=
  (span (dt z.1 z.2)).coprod (span (dx z.1 z.2))

theorem assemble_partials {τ : ℝ} {f dt dx : Field 3}
    (dT : ∀ z : ℝ × ℝ, z ∈ domain τ → HasDerivAt (fun t ↦ f t z.2) (dt z.1 z.2) z.1)
    (dX : ∀ z : ℝ × ℝ, z ∈ domain τ → HasDerivAt (f z.1) (dx z.1 z.2) z.2)
    (cT : ContinuousOn (fun z : ℝ × ℝ ↦ dt z.1 z.2) (domain τ))
    (cX : ContinuousOn (fun z : ℝ × ℝ ↦ dx z.1 z.2) (domain τ))
    {z : ℝ × ℝ} (hz : z ∈ domain τ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ f y.1 y.2) (partialMap dt dx z) z := by
  have ho : IsOpen (domain τ) := isOpen_Ioo.prod isOpen_univ
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ domain τ := ho.mem_nhds hz
  have et : ∀ᶠ w : ℝ × ℝ in 𝓝 z,
      HasFDerivAt (fun t ↦ f t w.2) (span (dt w.1 w.2)) w.1 :=
    hnear.mono fun w hw ↦ (dT w hw).hasFDerivAt
  have ex : ∀ᶠ w : ℝ × ℝ in 𝓝 z,
      HasFDerivAt (f w.1) (span (dx w.1 w.2)) w.2 :=
    hnear.mono fun w hw ↦ (dX w hw).hasFDerivAt
  have cs : Continuous span := (ContinuousLinearMap.toSpanSingletonLIE ℝ MajdaGradientBlowup.V).continuous
  exact (hasStrictFDerivAt_uncurry_coprod (f := f)
    (f₁ := fun t x ↦ span (dt t x)) (f₂ := fun t x ↦ span (dx t x)) et ex
    (cs.continuousAt.comp (cT.continuousAt hnear))
    (cs.continuousAt.comp (cX.continuousAt hnear))).hasFDerivAt

private theorem spatial_gradient_joint_c1 {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ E.first z.1 z.2) (domain τ) := by
  let dt : Field 3 := fun t x ↦ derivWithin E.first (Ico 0 τ) t x
  let dx : Field 3 := fun t x ↦ E.second t x
  have ho : IsOpen (domain τ) := isOpen_Ioo.prod isOpen_univ
  have ct : ContinuousOn (fun z : ℝ × ℝ ↦ dt z.1 z.2) (domain τ) :=
    spatial_evaluation_continuous ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico _ _)).mp E.firstTime).2
  have cx : ContinuousOn (fun z : ℝ × ℝ ↦ dx z.1 z.2) (domain τ) :=
    spatial_evaluation_continuous E.secondTime
  have ht (z : ℝ × ℝ) (hz : z ∈ domain τ) :
      HasDerivAt (fun t ↦ E.first t z.2) (dt z.1 z.2) z.1 := by
    have hmem : z.1 ∈ Ico 0 τ := Ioo_subset_Ico_self hz.1
    have h := (E.firstTime.differentiableOn (by simp) z.1 hmem).hasDerivWithinAt
    have ha := h.hasDerivAt (interior_mem_lifetime hz.1)
    exact (BoundedContinuousFunction.evalCLM ℝ z.2).hasFDerivAt.comp_hasDerivAt z.1 ha
  have hx (z : ℝ × ℝ) (hz : z ∈ domain τ) :
      HasDerivAt (E.first z.1) (dx z.1 z.2) z.2 :=
    E.spatial_second z.1 (Ioo_subset_Ico_self hz.1) z.2
  have hd (z : ℝ × ℝ) (hz : z ∈ domain τ) :=
    assemble_partials (f := fun t x ↦ E.first t x) ht hx ct cx (z := z) hz
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have cs : Continuous span := (ContinuousLinearMap.toSpanSingletonLIE ℝ MajdaGradientBlowup.V).continuous
  apply (contDiffOn_zero.mpr
    ((cs.comp_continuousOn ct).continuousLinearMapCoprod (cs.comp_continuousOn cx))).congr
  intro z hz
  exact (hd z hz).fderiv

theorem embedded_joint_c2 {ε τ : ℝ} {u : Field 3}
    (hu : C1SolutionOn univ flux (packetDatum ε) u (Ico 0 τ)) (E : EmbeddedH3 u τ) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ u z.1 z.2) (domain τ) := by
  let dx : Field 3 := fun t x ↦ E.first t x
  let dt : Field 3 := fun t x ↦ -(fderiv ℝ flux (u t x)) (dx t x)
  have ho : IsOpen (domain τ) := isOpen_Ioo.prod isOpen_univ
  have hc : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ u z.1 z.2) (domain τ) :=
    hu.1.mono (fun _ hz ↦ ⟨Ioo_subset_Ico_self hz.1, trivial⟩)
  have cx : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ dx z.1 z.2) (domain τ) :=
    spatial_gradient_joint_c1 E
  have ct : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ dt z.1 z.2) (domain τ) := by
    have hf : ContDiff ℝ 1 (fderiv ℝ flux) :=
      Geometry.analyticFlux_statement.fderiv_right (by simp)
    exact ((hf.comp_contDiffOn hc).clm_apply cx).neg
  have hx (z : ℝ × ℝ) (hz : z ∈ domain τ) :
      HasDerivAt (u z.1) (dx z.1 z.2) z.2 :=
    (E.spatial_first z.1 (Ioo_subset_Ico_self hz.1) z.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun x ↦ (E.value_get z.1 (Ioo_subset_Ico_self hz.1) x).symm))
  have ht (z : ℝ × ℝ) (hz : z ∈ domain τ) :
      HasDerivAt (fun t ↦ u t z.2) (dt z.1 z.2) z.1 := by
    have hmem : z.1 ∈ Ico 0 τ := Ioo_subset_Ico_self hz.1
    have hF := (Geometry.analyticFlux_statement.differentiable (by simp) (u z.1 z.2)).hasFDerivAt
    have he := (hF.comp_hasDerivAt z.2 (hx z hz)).deriv
    have law := (hu.2.2 z.1 hmem z.2).2.hasDerivAt (interior_mem_lifetime hz.1)
    simp only [dt, ← he] at ⊢
    exact law
  have hd := fun z hz ↦ assemble_partials ht hx ct.continuousOn cx.continuousOn (z := z) hz
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  let spanL := (ContinuousLinearMap.toSpanSingletonCLE : MajdaGradientBlowup.V ≃L[ℝ] (ℝ →L[ℝ] MajdaGradientBlowup.V))
  let pairL := (ContinuousLinearMap.coprodEquivL ℝ :
    ((ℝ →L[ℝ] MajdaGradientBlowup.V) × (ℝ →L[ℝ] MajdaGradientBlowup.V)) ≃L[ℝ] ((ℝ × ℝ) →L[ℝ] MajdaGradientBlowup.V))
  have hspanT := spanL.contDiff.comp_contDiffOn ct
  have hspanX := spanL.contDiff.comp_contDiffOn cx
  apply (pairL.contDiff.comp_contDiffOn (hspanT.prodMk hspanX)).congr
  intro z hz
  exact (hd z hz).fderiv

end MajdaGradientBlowup.Proofs.PaperRoute
