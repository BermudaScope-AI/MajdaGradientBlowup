import MajdaGradientBlowup.Proofs.Quoted69Higher
import MajdaGradientBlowup.Proofs.HigherJoint
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Lemma 6.31's last step. The equation gives the time derivative of each
spatial derivative as a smooth function of finitely many spatial derivatives.
Induction gives the joint derivatives, including the time boundary. -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped ContDiff BoundedContinuousFunction Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

private def jet (u : Field 3) (j : ℕ) : Field 3 :=
  fun t x ↦ iteratedDeriv j (u t) x

private def rhs (v : ℝ → V) (x : ℝ) : V :=
  -(fderiv ℝ flux (v x)) (deriv v x)

private theorem finite_jet_formula (j : ℕ) :
    ∃ (m : ℕ) (P : (Fin m → V) → V), ContDiff ℝ ∞ P ∧
      ∀ (v : ℝ → V), ContDiff ℝ ∞ v → ∀ x,
        iteratedDeriv j (rhs v) x = P (fun i ↦ iteratedDeriv i.val v x) := by
  induction j with
  | zero =>
    let P : (Fin 2 → V) → V := fun w ↦ -(fderiv ℝ flux (w 0)) (w 1)
    have hf : ContDiff ℝ ∞ flux := Geometry.analyticFlux_statement.of_le le_top
    have hF : ContDiff ℝ ∞ (fderiv ℝ flux) := hf.fderiv_right (by simp)
    refine ⟨2, P, ((hF.comp (contDiff_apply ℝ V (0 : Fin 2))).clm_apply
      (contDiff_apply ℝ V (1 : Fin 2))).neg, ?_⟩
    intro v _ x
    simp [P, rhs, iteratedDeriv_succ, iteratedDeriv_zero]
  | succ j ih =>
    obtain ⟨m, P, hP, hEq⟩ := ih
    let Pnext : (Fin (m+1) → V) → V := fun w ↦
      fderiv ℝ P (fun i ↦ w i.castSucc) (fun i ↦ w i.succ)
    have hF : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
    refine ⟨m+1, Pnext, ?_, ?_⟩
    · exact (hF.comp (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ V i.castSucc)).clm_apply
        (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ V i.succ)
    · intro v hv x
      let W (y : ℝ) (i : Fin m) := iteratedDeriv i.val v y
      let W' (i : Fin m) := iteratedDeriv (i.val+1) v x
      have hd : HasDerivAt W W' x := by
        apply hasDerivAt_pi.mpr
        intro i
        rcases contDiff_nat_iff_iteratedDeriv.mp (contDiff_infty.mp hv (i.val+1)) with ⟨_,hd⟩
        simpa only [W, W', iteratedDeriv_succ] using
          (hd i.val (Nat.lt_succ_self _) x).hasDerivAt
      have heq : iteratedDeriv j (rhs v) = fun y ↦ P (W y) := funext (hEq v hv)
      rw [iteratedDeriv_succ, heq]
      exact ((hP.differentiable (by simp) (W x)).hasFDerivAt.comp_hasDerivAt x hd).deriv

private theorem profiles_get {S : ℝ} {u : Field 3} {n : ℕ}
    {f : ℝ → BoundedSpatialJet n}
    (hval : ∀ t ∈ Icc 0 S, ∀ x, jetProjection 0 (f t) x = u t x)
    {t : ℝ} (ht : t ∈ Icc 0 S) (j : ℕ) (hj : j ≤ n) :
    (⇑(jetProjection ⟨j,Nat.lt_succ_of_le hj⟩ (f t))) = jet u j t := by
  rw [← jetProjection_iterated (f t) j hj]
  exact congrArg (iteratedDeriv j) (funext (hval t ht))

private theorem spatial_jets_continuous {S : ℝ} {u : Field 3}
    (D : SmoothSpatialTimeData u S) (j : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ jet u j z.1 z.2) (Icc 0 S ×ˢ univ) := by
  obtain ⟨f,hf,hval⟩ := D j
  let P : BoundedSpatialJet j →L[ℝ] SpatialProfile := jetProjection ⟨j,Nat.lt_succ_self _⟩
  have hc := P.continuous.comp_continuousOn (hf.continuousOn.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Icc (0:ℝ) S ×ˢ (univ : Set ℝ)) (Icc 0 S) from fun _ h ↦ h.1))
  have he := ContinuousEval.continuous_eval.comp_continuousOn (hc.prodMk continuous_snd.continuousOn)
  exact he.congr (fun z hz ↦ congrFun (profiles_get hval hz.1 j le_rfl) z.2 |>.symm)

private def jetEval {n : ℕ} (i : Fin (n+1)) (x : ℝ) :
    BoundedSpatialJet n →L[ℝ] V :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (jetProjection i)

private theorem evaluate_time_curve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 S)) {t : ℝ} (ht : t ∈ Icc 0 S) (L : E →L[ℝ] F) :
    HasDerivWithinAt (⇑L ∘ f) (L (derivWithin f (Icc 0 S) t)) (Icc 0 S) t := by
  have hd : HasDerivWithinAt f (derivWithin f (Icc 0 S) t) (Icc 0 S) t :=
    (hf.differentiableOn (by simp) t ht).hasDerivWithinAt
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hd

private theorem zeroth_time_derivative {S ε : ℝ} {u : Field 3}
    (hu : C1SolutionOn univ flux (packetDatum ε) u (Icc 0 S)) (D : SmoothSpatialTimeData u S)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ u s x) (rhs (u t) x) (Icc 0 S) t := by
  obtain ⟨g,_,hg⟩ := D 1
  have he : (⇑(jetProjection 0 (g t))) = u t := funext (hg t ht)
  have hx : HasDerivAt (u t) (deriv (u t) x) x := by
    rw [← he]
    exact (jetProjection_spatial (g t) (j := 0) (by decide) x).differentiableAt.hasDerivAt
  have hF := (Geometry.analyticFlux_statement.differentiable (by simp) (u t x)).hasFDerivAt
  have hFlux : deriv (fun y ↦ flux (u t y)) x = fderiv ℝ flux (u t x) (deriv (u t) x) :=
    (hF.comp_hasDerivAt x hx).deriv
  rw [rhs, ← hFlux]
  exact (hu.2.2 t ht x).2

private theorem time_derivative_of_jet {S ε : ℝ} {u : Field 3}
    (hu : C1SolutionOn univ flux (packetDatum ε) u (Icc 0 S)) (D : SmoothSpatialTimeData u S)
    (hS : 0 < S) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    HasDerivWithinAt (fun a ↦ jet u j a x)
      (iteratedDeriv j (rhs (u t)) x) (Icc 0 S) t := by
  obtain ⟨f,hf,hval⟩ := D j
  let d := derivWithin f (Icc 0 S) t
  let E := fun (i : Fin (j+1)) y ↦ jetEval (n := j) i y
  have hEval (i : Fin (j+1)) (y : ℝ) :
      HasDerivWithinAt (⇑(E i y) ∘ f) (E i y d) (Icc 0 S) t :=
    evaluate_time_curve (E := BoundedSpatialJet j) (F := V) hf ht (E i y)
  have hZero : (⇑(jetProjection 0 d)) = rhs (u t) := by
    funext y
    have hQuote : HasDerivWithinAt (fun s ↦ u s y) (E 0 y d) (Icc 0 S) t := by
      apply (hEval 0 y).congr
      · exact fun s hs ↦ (hval s hs y).symm
      · exact (hval t ht y).symm
    have hEq := (hQuote.derivWithin (uniqueDiffOn_Icc hS t ht)).symm.trans
      ((zeroth_time_derivative hu D ht y).derivWithin (uniqueDiffOn_Icc hS t ht))
    exact hEq
  let i : Fin (j+1) := ⟨j,Nat.lt_succ_self _⟩
  have hOn : HasDerivWithinAt (fun a ↦ jet u j a x) (E i x d) (Icc 0 S) t := by
    apply (hEval i x).congr
    · exact fun s hs ↦ (congrFun (profiles_get hval hs j le_rfl) x).symm
    · exact (congrFun (profiles_get hval ht j le_rfl) x).symm
  have hDiff : E i x d = iteratedDeriv j (rhs (u t)) x := by
    change jetProjection ⟨j,Nat.lt_succ_self _⟩ d x = _
    rw [← jetProjection_iterated d j le_rfl, hZero]
  rw [hDiff] at hOn
  exact hOn

private theorem spatial_derivative_of_jet {S : ℝ} {u : Field 3}
    (D : SmoothSpatialTimeData u S) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : ℝ) :
    HasDerivAt (jet u j t) (jet u (j+1) t x) x := by
  obtain ⟨f,_,hval⟩ := D (j+1)
  have h := jetProjection_spatial (f t) (j := j) (Nat.lt_succ_self _) x
  rw [profiles_get hval ht j (Nat.le_succ _), profiles_get hval ht (j+1) le_rfl] at h
  exact h

private theorem spatial_smooth {S : ℝ} {u : Field 3} (D : SmoothSpatialTimeData u S)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (u t) := by
  apply contDiff_infty.mpr
  intro j
  obtain ⟨f,_,hval⟩ := D j
  rw [← funext (hval t ht)]
  exact smooth_spatial_profile (f t)

private theorem assemble_closed_partials {S : ℝ} {f dt dx : Field 3}
    (hS : 0 < S)
    (cf : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc 0 S ×ˢ univ))
    (ct : ContinuousOn (fun z : ℝ × ℝ ↦ dt z.1 z.2) (Icc 0 S ×ˢ univ))
    (cx : ContinuousOn (fun z : ℝ × ℝ ↦ dx z.1 z.2) (Icc 0 S ×ˢ univ))
    (ht : ∀ z : ℝ × ℝ, z ∈ Icc 0 S ×ˢ (univ : Set ℝ) →
      HasDerivWithinAt (fun t ↦ f t z.2) (dt z.1 z.2) (Icc 0 S) z.1)
    (hx : ∀ z : ℝ × ℝ, z ∈ Icc 0 S ×ˢ (univ : Set ℝ) →
      HasDerivAt (f z.1) (dx z.1 z.2) z.2)
    {z : ℝ × ℝ} (hz : z ∈ Icc 0 S ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt (fun y : ℝ × ℝ ↦ f y.1 y.2) (partialMap dt dx z)
      (Icc 0 S ×ˢ univ) z := by
  have hsub : domain S ⊆ Icc 0 S ×ˢ (univ : Set ℝ) :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, trivial⟩
  have hclos : closure (domain S) = Icc 0 S ×ˢ (univ : Set ℝ) := by
    simp only [domain, closure_prod_eq, closure_univ, closure_Ioo (ne_of_lt hS)]
  have hi (w : ℝ × ℝ) (hw : w ∈ domain S) :=
    assemble_partials (fun w hw ↦ (ht w (hsub hw)).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hw.1.1 hw.1.2) Ioo_subset_Icc_self))
      (fun w hw ↦ hx w (hsub hw)) (ct.mono hsub) (cx.mono hsub) (z := w) hw
  have cs : Continuous span := (ContinuousLinearMap.toSpanSingletonLIE ℝ MajdaGradientBlowup.V).continuous
  have cD : ContinuousOn (partialMap dt dx) (Icc 0 S ×ˢ (univ : Set ℝ)) :=
    (cs.comp_continuousOn ct).continuousLinearMapCoprod (cs.comp_continuousOn cx)
  rw [← hclos]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun w hw ↦ (hi w hw).differentiableAt.differentiableWithinAt)
    ((convex_Ioo (0:ℝ) S).prod convex_univ) (isOpen_Ioo.prod isOpen_univ)
  · intro w hw
    exact (cf w (hclos ▸ hw)).mono hsub
  · have hlim := (cD z hz).mono hsub
    apply hlim.congr'
    exact (eventually_mem_nhdsWithin.mono fun w hw ↦ (hi w hw).fderiv.symm)

/-- Apply the time equation to all spatial derivatives simultaneously, exactly
as in the last paragraph of Lemma 6.31. -/
theorem joint_smooth_from_spatial_time {S ε : ℝ} {u : Field 3}
    (hS : 0 < S) (hu : C1SolutionOn univ flux (packetDatum ε) u (Icc 0 S))
    (D : SmoothSpatialTimeData u S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ u z.1 z.2) (Icc 0 S ×ˢ univ) := by
  let J := Icc (0:ℝ) S ×ˢ (univ : Set ℝ)
  have huni : UniqueDiffOn ℝ J := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  have hx (j : ℕ) (z : ℝ × ℝ) (hz : z ∈ J) :=
    spatial_derivative_of_jet D j hz.1 z.2
  let T (j : ℕ) : Field 3 := fun t x ↦ iteratedDeriv j (rhs (u t)) x
  have ht (j : ℕ) (z : ℝ × ℝ) (hz : z ∈ J) :=
    time_derivative_of_jet hu D hS j hz.1 z.2
  have hJets (n : ℕ) : ∀ j : ℕ,
      ContDiffOn ℝ (n : ℕ∞ω) (fun z : ℝ × ℝ ↦ jet u j z.1 z.2) J := by
    induction n with
    | zero =>
      exact fun j ↦ contDiffOn_zero.mpr (spatial_jets_continuous D j)
    | succ n ih =>
      intro j
      obtain ⟨m,P,hP,hP_eq⟩ := finite_jet_formula j
      have hp : ContDiffOn ℝ (n : ℕ∞ω) (fun z : ℝ × ℝ ↦ T j z.1 z.2) J := by
        have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤)
        apply ((hP.of_le hle).comp_contDiffOn (contDiffOn_pi.mpr fun i : Fin m ↦ ih i.val)).congr
        intro z hz
        exact hP_eq (u z.1) (spatial_smooth D hz.1) z.2
      have hd (z : ℝ × ℝ) (hz : z ∈ J) := assemble_closed_partials hS (ih j).continuousOn
        hp.continuousOn (ih (j+1)).continuousOn (ht j) (hx j) hz
      let spanL := (ContinuousLinearMap.toSpanSingletonCLE : V ≃L[ℝ] (ℝ →L[ℝ] V))
      let pairL := (ContinuousLinearMap.coprodEquivL ℝ :
        ((ℝ →L[ℝ] V) × (ℝ →L[ℝ] V)) ≃L[ℝ] ((ℝ × ℝ) →L[ℝ] V))
      have hD : ContDiffOn ℝ (n : ℕ∞ω) (partialMap (T j) (jet u (j+1))) J :=
        pairL.contDiff.comp_contDiffOn
          ((spanL.contDiff.comp_contDiffOn hp).prodMk (spanL.contDiff.comp_contDiffOn (ih (j+1))))
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huni]
      exact ⟨by simp, _, hD, hd⟩
  apply contDiffOn_infty.mpr
  intro n
  simpa only [jet, iteratedDeriv_zero] using hJets n 0

theorem selected_joint_from_citations (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder)
    (hUnique : QuotedH3Uniqueness) (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ ↦ selectedField (selectedFromCitations h69 hEmbed) n z.1 z.2)
      (Icc 0 (scale n) ×ˢ univ) := by
  let P := selectedFromCitations h69 hEmbed n
  have hS : scale n ∈ Ioo (0:ℝ) 1 := ⟨Datum.actual_scale_pos n, Datum.actual_scale_lt_one n⟩
  obtain ⟨b⟩ := Envelope.envelopeData_exists hS
  have he := Scales.actual_frequency n
  have hPast := past_window P b hS he.1 he.2.le
  have hSub : Icc 0 (scale n) ⊆ Ico 0 P.τ :=
    fun _ ht ↦ ⟨ht.1,ht.2.trans_lt hPast⟩
  have hV : C1SolutionOn univ flux (packetDatum (freqParam n)) (physical P.Y) (Icc 0 (scale n)) := by
    refine ⟨P.solution.1.mono (fun _ hz ↦ ⟨hSub hz.1,trivial⟩), P.solution.2.1, ?_⟩
    intro t ht x
    have h := P.solution.2.2.1 t (hSub ht) x
    exact ⟨h.1, by simpa only [zero_sub] using h.2.mono (fun s hs ↦ hs.1)⟩
  exact joint_smooth_from_spatial_time hS.1 hV
    (single_packet_spatial_time_from_citations P b h69 hEmbed hUnique hS he.1 he.2.le)

theorem packed_joint_from_citations (h69 : QuotedTheorem69) (hEmbed : QuotedEmbeddingOrder)
    (hUnique : QuotedH3Uniqueness) :
    Higher.JointSmoothOnWindow (Higher.packedTime (selectedField (selectedFromCitations h69 hEmbed))) :=
  Higher.smooth_gluing _ (selected_joint_from_citations h69 hEmbed hUnique)

end MajdaGradientBlowup.Proofs.PaperRoute
