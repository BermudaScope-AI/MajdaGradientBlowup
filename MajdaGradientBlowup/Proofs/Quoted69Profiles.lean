import MajdaGradientBlowup.Proofs.Quoted69Embedding
import MajdaGradientBlowup.Proofs.CompactSets
import Mathlib.Analysis.Calculus.MeanValue

/-! The paragraph after (6.44) on continuity of the chart variables and the
actual characteristic gradients in the spatial supremum norm. On a proper
time window the states occupy a compact ball. The smooth maps are Lipschitz
there, and the product in (L(U)U_x) is taken in the bounded profile space. -/

noncomputable section
open MajdaGradientBlowup MajdaGradientBlowup.Compatibility Set Filter Metric
open scoped BoundedContinuousFunction ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

private def postCompose {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) (v : ℝ →ᵇ E) : ℝ →ᵇ F := by
  let B := ((isCompact_closedBall (0:E) ‖v‖).image (hf.norm)).bddAbove
  refine BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f (v x))
    (hf.comp v.continuous) B.choose ?_
  intro x
  exact B.choose_spec (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (v.norm_coe_le_norm x)))

private theorem postCompose_apply {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) (v : ℝ →ᵇ E) (x : ℝ) :
    postCompose f hf v x = f (v x) := rfl

private theorem postCompose_lipschitzOn {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) {C : NNReal} {s : Set E}
    (hL : LipschitzOnWith C f s) :
    LipschitzOnWith C (postCompose f hf) {v : ℝ →ᵇ E | ∀ x, v x ∈ s} := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro v hv w hw
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  rw [postCompose_apply, postCompose_apply]
  exact ((lipschitzOnWith_iff_dist_le_mul.mp hL) (v x) (hv x) (w x) (hw x)).trans
    (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist x) C.coe_nonneg)

private theorem postCompose_time_continuous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) {τ : ℝ}
    {v : ℝ → ℝ →ᵇ E} (hv : ContinuousOn v (Ico 0 τ)) :
    ContinuousOn (fun t ↦ postCompose f hf.continuous (v t)) (Ico 0 τ) := by
  intro t ht
  let T := (t+τ)/2
  have htT : t < T := by dsimp [T]; linarith only [ht.2]
  have hTτ : T < τ := by dsimp [T]; linarith only [ht.2]
  have hsub : Icc 0 T ⊆ Ico 0 τ := fun _ hs ↦ ⟨hs.1,hs.2.trans_lt hTτ⟩
  have hvT := hv.mono hsub
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hvT.norm).bddAbove
  have hfd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:E) M).image (continuous_nnnorm.comp hfd)).bddAbove
  have hL : LipschitzOnWith C f (closedBall 0 M) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ ↦ hf.differentiable (by simp) x)
      (fun x hx ↦ hC (mem_image_of_mem _ hx))
  have hc := (postCompose_lipschitzOn f hf.continuous hL).continuousOn.comp hvT
    (show MapsTo v (Icc 0 T) {w : ℝ →ᵇ E | ∀ x, w x ∈ closedBall 0 M} from
      fun s hs x ↦ mem_closedBall_zero_iff.mpr
        ((v s).norm_coe_le_norm x |>.trans (hM (mem_image_of_mem _ hs))))
  apply (hc t ⟨ht.1,htT.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs hsT
  exact ⟨hs.1,hsT.le⟩

def inverseChartField (u : Field 3) : SF :=
  fun z : ℝ × ℝ ↦ Geometry.chartEquiv.symm (u z.1 z.2)

theorem physical_inverseChartField (u : Field 3) : physical (inverseChartField u) = u := by
  funext t x
  exact Geometry.chartEquiv.apply_symm_apply (u t x)

private theorem normalized_contDiff : ContDiff ℝ 1 StateSets.normalized := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1
    (fun U ↦ ∑ j, Bounds.baseInv i j * Geometry.chartEquiv.symm U j)
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (contDiff_pi.mp (Geometry.inverse_analytic.of_le le_top) j)

private theorem base_right (Y : V) : Bounds.base.mulVec (Bounds.baseInv.mulVec Y) = Y := by
  have hl := Geometry.Coeff.left_right (Geometry.coeff 0)
    ((zero_lt_one.trans (Geometry.chart_r_bounds 0).1).ne')
  change (Geometry.coeff 0).Rhat.mulVec ((Geometry.coeff 0).Lhat.mulVec Y) = Y
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hl,Matrix.one_mulVec]

def stateProfile {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) (t : ℝ) : SpatialProfile :=
  postCompose StateSets.normalized normalized_contDiff.continuous (E.value t)

theorem stateProfile_continuous {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) :
    ContinuousOn (stateProfile E) (Ico 0 τ) :=
  postCompose_time_continuous _ normalized_contDiff E.valueTime.continuousOn

theorem stateProfile_chart {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) {t : ℝ}
    (ht : t ∈ Ico 0 τ) (x : ℝ) :
    inverseChartField u (t,x) = Bounds.base.mulVec (stateProfile E t x) := by
  change Geometry.chartEquiv.symm (u t x) =
    Bounds.base.mulVec (Bounds.baseInv.mulVec (Geometry.chartEquiv.symm (E.value t x)))
  rw [E.value_get t ht x, base_right]

theorem EmbeddedH3.spatial_deriv {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ)
    {t : ℝ} (ht : t ∈ Ico 0 τ) (x : ℝ) :
    deriv (u t) x = E.first t x :=
  ((E.spatial_first t ht x).congr_of_eventuallyEq
    (Eventually.of_forall (fun y ↦ (E.value_get t ht y).symm))).deriv

private def coframeEntry (i j : Fin 3) (U : V) : ℝ :=
  (Geometry.coeff (Geometry.chartEquiv.symm U)).L i j

private theorem coframeEntry_contDiff (i j : Fin 3) : ContDiff ℝ 1 (coframeEntry i j) :=
  (((Geometry.matrix_entries_analytic i j).2.2.comp Geometry.inverse_analytic).of_le le_top)

private def coframeProfile {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ)
    (i j : Fin 3) (t : ℝ) : ℝ →ᵇ ℝ :=
  postCompose (coframeEntry i j) (coframeEntry_contDiff i j).continuous (E.value t)

def projectedProfile {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) (t : ℝ) : SpatialProfile :=
  Transport.packBCF (fun i : Fin 3 ↦ ∑ j : Fin 3,
    coframeProfile E i j t * Transport.coordBCF (E.first t) j)

theorem projectedProfile_continuous {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ) :
    ContinuousOn (projectedProfile E) (Ico 0 τ) := by
  unfold projectedProfile
  apply Transport.packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_finsetSum _ fun j _ ↦
    (postCompose_time_continuous _ (coframeEntry_contDiff i j) E.valueTime.continuousOn).mul
      ((Transport.coordBCF_continuous j).comp_continuousOn E.firstTime.continuousOn)

theorem projectedProfile_gauge {u : Field 3} {τ : ℝ} (E : EmbeddedH3 u τ)
    {t : ℝ} (ht : t ∈ Ico 0 τ) (x : ℝ) :
    projectedProfile E t x = gauge (inverseChartField u) t x := by
  rw [show gauge (inverseChartField u) t x =
    (Geometry.coeff (Geometry.chartEquiv.symm (u t x))).L.mulVec (deriv (u t) x) from by
      unfold gauge
      rw [physical_inverseChartField]
      rfl]
  rw [E.spatial_deriv ht x]
  ext i
  change (∑ j : Fin 3, coframeProfile E i j t x * (E.first t) x j) =
    ∑ j : Fin 3, coframeEntry i j (u t x) * (E.first t) x j
  simp only [coframeProfile, postCompose_apply, E.value_get t ht x]

theorem inverseChartField_joint_c2 {ε τ : ℝ} {u : Field 3}
    (hu : C1SolutionOn univ flux (packetDatum ε) u (Ico 0 τ)) (E : EmbeddedH3 u τ) :
    ContDiffOn ℝ 2 (inverseChartField u) (domain τ) :=
  (Geometry.inverse_analytic.of_le le_top).comp_contDiffOn (embedded_joint_c2 hu E)

/-- Use the same equation and its embedded bounded spatial profiles on every
proper closed time strip. This does not use any packet bound or conclusion. -/
theorem classical_of_embedding {ε τ : ℝ} {u : Field 3}
    (hu : C1SolutionOn univ flux (packetDatum ε) u (Ico 0 τ)) (E : EmbeddedH3 u τ) :
    MajdaGradientBlowup.Classical univ flux (fun _ ↦ 0) (packetDatum ε) u τ := by
  refine ⟨hu.1,hu.2.1,?_,?_⟩
  · intro t ht x
    refine ⟨mem_univ _,?_⟩
    have he : Ico 0 τ =ᶠ[𝓝 t] Ici 0 := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      apply propext
      change (s ∈ Ico 0 τ) ↔ (s ∈ Ici 0)
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,hs⟩⟩
    simpa only [zero_sub] using (hu.2.2 t ht x).2.congr_set he
  · intro T hT
    have hsub : Icc 0 T ⊆ Ico 0 τ :=
      fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT.2⟩
    have hc : ContinuousOn (fun t ↦ ‖E.value t‖ + ‖E.first t‖) (Icc 0 T) :=
      ((E.valueTime.continuousOn.mono hsub).norm).add ((E.firstTime.continuousOn.mono hsub).norm)
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    refine ⟨B,fun t ht x ↦ ?_⟩
    rw [← E.value_get t (hsub ht) x, E.spatial_deriv (hsub ht) x]
    exact (add_le_add ((E.value t).norm_coe_le_norm x) ((E.first t).norm_coe_le_norm x)).trans
      (hB (mem_image_of_mem _ ht))

end MajdaGradientBlowup.Proofs.PaperRoute
