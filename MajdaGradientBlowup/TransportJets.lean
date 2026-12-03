import MajdaGradientBlowup.SpatialC1
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Submodule

open Set Filter Metric
open scoped ZeroAtInfty Topology NNReal ContDiff

noncomputable section

namespace MajdaGradientBlowup.Transport

abbrev JetSpace (m : ℕ) := Fin m → SpatialC1
abbrev Jet (m : ℕ) := State m × State m

def sample {m} (v : JetSpace m) (x : ℝ) : Jet m :=
  (fun j ↦ (v j).val.1 x, fun j ↦ (v j).val.2 x)

theorem sample_cont {m} (v : JetSpace m) : Continuous (sample v) :=
  (continuous_pi fun j ↦ (v j).val.1.continuous).prodMk
    (continuous_pi fun j ↦ (v j).val.2.continuous)

theorem sample_vanish {m} (v : JetSpace m) : Tendsto (sample v) (cocompact ℝ) (𝓝 0) :=
  (tendsto_pi_nhds.mpr (fun j ↦ zero_at_infty (v j).val.1)).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun j ↦ zero_at_infty (v j).val.2))

theorem sample_hasDerivAt {m} (v : JetSpace m) (x : ℝ) :
    HasDerivAt (fun z ↦ (sample v z).1) (sample v x).2 x :=
  hasDerivAt_pi.mpr fun j ↦ (v j).property x

def jetMap {m} (f : State m → State m) (z : Jet m) : Jet m :=
  (f z.1, fderiv ℝ f z.1 z.2)

theorem jetMap_contDiff {m} {f : State m → State m} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (jetMap f) := by
  apply ContDiff.prodMk
  · exact (hf.of_le (by norm_num)).comp contDiff_fst
  · exact ((hf.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_apply contDiff_snd

@[simp] theorem jetMap_zero {m} {f : State m → State m} (h : f 0 = 0) :
    jetMap f 0 = 0 := by simp [jetMap,h]

/-- An actual component of f composed with the spatial profiles; its second component
is the derivative given by the chain rule. -/
def composeRow {m} (f : State m → State m) (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    (v : JetSpace m) (i : Fin m) : SpatialC1 := by
  let z := fun x ↦ jetMap f (sample v x)
  have hc : Continuous z := (jetMap_contDiff hf).continuous.comp (sample_cont v)
  have hz : Tendsto z (cocompact ℝ) (𝓝 0) := by
    simpa only [z, Function.comp_def, jetMap_zero h0] using
      ((jetMap_contDiff hf).continuous.tendsto 0).comp (sample_vanish v)
  let a : C₀(ℝ, ℝ) :=
    { toFun := fun x ↦ (z x).1 i
      continuous_toFun := (continuous_apply i).comp hc.fst
      zero_at_infty' := ((continuous_apply i).comp continuous_fst).tendsto 0 |>.comp hz }
  let b : C₀(ℝ, ℝ) :=
    { toFun := fun x ↦ (z x).2 i
      continuous_toFun := (continuous_apply i).comp hc.snd
      zero_at_infty' := ((continuous_apply i).comp continuous_snd).tendsto 0 |>.comp hz }
  refine ⟨(a,b), ?_⟩
  intro x
  have h := (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    x (sample_hasDerivAt v x)
  exact (hasDerivAt_pi.mp h) i

def jetRhs {m} (c : State m) (f : State m → State m) (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (t : ℝ) (v : JetSpace m) : JetSpace m :=
  fun i ↦ composeRow f hf h0 (fun j ↦ shiftC1 ((c i-c j)*t) (v j)) i

/-- Limit and norm bounds on a jet are controlled by the actual supremum norm on space. -/
theorem sample_dist {m} (v w : JetSpace m) (x : ℝ) :
    dist (sample v x) (sample w x) ≤ dist v w := by
  apply max_le
  · apply (dist_pi_le_iff dist_nonneg).2
    intro j
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (f := (v j).val.1.toBCF) (g := (w j).val.1.toBCF) x).trans
      ((le_max_left _ _).trans (dist_le_pi_dist v w j))
  · apply (dist_pi_le_iff dist_nonneg).2
    intro j
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (f := (v j).val.2.toBCF) (g := (w j).val.2.toBCF) x).trans
      ((le_max_right _ _).trans (dist_le_pi_dist v w j))

@[simp] theorem sample_zero {m} (x : ℝ) : sample (0 : JetSpace m) x = 0 := rfl

theorem sample_norm {m} (v : JetSpace m) (x : ℝ) : ‖sample v x‖ ≤ ‖v‖ := by
  simpa only [sample_zero, dist_zero_right (sample v x), dist_zero_right v] using sample_dist v 0 x

private theorem jet_dist_le {v w : SpatialC1} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ x, dist (v.val.1 x) (w.val.1 x) ≤ r)
    (hd : ∀ x, dist (v.val.2 x) (w.val.2 x) ≤ r) : dist v w ≤ r := by
  apply max_le
  · exact (BoundedContinuousFunction.dist_le (f := v.val.1.toBCF) (g := w.val.1.toBCF) hr).2 hv
  · exact (BoundedContinuousFunction.dist_le (f := v.val.2.toBCF) (g := w.val.2.toBCF) hr).2 hd

theorem shiftC1_dist_le (a : ℝ) (v w : SpatialC1) :
    dist (shiftC1 a v) (shiftC1 a w) ≤ dist v w := by
  apply jet_dist_le dist_nonneg
  · intro x
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (f := v.val.1.toBCF) (g := w.val.1.toBCF) (x+a)).trans (le_max_left _ _)
  · intro x
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (f := v.val.2.toBCF) (g := w.val.2.toBCF) (x+a)).trans (le_max_right _ _)

def shiftRow {m} (c : State m) (i : Fin m) (t : ℝ) (v : JetSpace m) : JetSpace m :=
  fun j ↦ shiftC1 ((c i-c j)*t) (v j)

theorem shiftRow_dist_le {m} (c : State m) (i : Fin m) (t : ℝ) (v w : JetSpace m) :
    dist (shiftRow c i t v) (shiftRow c i t w) ≤ dist v w :=
  (dist_pi_le_iff dist_nonneg).2 fun j ↦ (shiftC1_dist_le _ _ _).trans (dist_le_pi_dist v w j)

@[simp] theorem shiftRow_zero {m} (c : State m) (i : Fin m) (t : ℝ) :
    shiftRow c i t 0 = 0 := by
  funext j
  apply Subtype.ext
  apply Prod.ext <;> ext x <;> rfl

theorem shiftRow_norm_le {m} (c : State m) (i : Fin m) (t : ℝ) (v : JetSpace m) :
    ‖shiftRow c i t v‖ ≤ ‖v‖ := by
  simpa only [shiftRow_zero, dist_zero_right (shiftRow c i t v), dist_zero_right v] using
    shiftRow_dist_le c i t v 0

theorem continuous_shiftRow {m} (c : State m) (i : Fin m) (v : JetSpace m) :
    Continuous (fun t ↦ shiftRow c i t v) :=
  continuous_pi fun j ↦ (continuous_shiftC1 (v j)).comp (continuous_const.mul continuous_id)

theorem composeRow_lip {m} {f : State m → State m} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    {K : ℝ≥0} {M : ℝ} (hK : LipschitzOnWith K (jetMap f) (closedBall 0 M)) (i : Fin m) :
    LipschitzOnWith K (fun v : JetSpace m ↦ composeRow f hf h0 v i) (closedBall 0 M) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [mem_closedBall, dist_zero_right v] at hv
  rw [mem_closedBall, dist_zero_right w] at hw
  have h (x : ℝ) :
      dist (jetMap f (sample v x)) (jetMap f (sample w x)) ≤ K*dist v w := by
    have h1 : sample v x ∈ closedBall 0 M := mem_closedBall.mpr
      (by simpa only [dist_zero_right] using (sample_norm v x).trans hv)
    have h2 : sample w x ∈ closedBall 0 M := mem_closedBall.mpr
      (by simpa only [dist_zero_right] using (sample_norm w x).trans hw)
    exact (hK.dist_le_mul _ h1 _ h2).trans
      (mul_le_mul_of_nonneg_left (sample_dist v w x) K.2)
  apply jet_dist_le (mul_nonneg K.2 dist_nonneg)
  · intro x
    exact (dist_le_pi_dist _ _ i).trans ((le_max_left _ _).trans (h x))
  · intro x
    exact (dist_le_pi_dist _ _ i).trans ((le_max_right _ _).trans (h x))

theorem jetMap_ball_lip {m} {f : State m → State m} (hf : ContDiff ℝ 2 f) (M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (jetMap f) (closedBall 0 M) :=
  (jetMap_contDiff hf).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)

theorem jetRhs_ball_lip {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) {M : ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K (jetMap f) (closedBall 0 M)) (t : ℝ) :
    LipschitzOnWith K (jetRhs c f hf h0 t) (closedBall 0 M) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [mem_closedBall, dist_zero_right v] at hv
  rw [mem_closedBall, dist_zero_right w] at hw
  apply (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2
  intro i
  apply ((composeRow_lip hf h0 hK i).dist_le_mul _ ?_ _ ?_).trans
    (mul_le_mul_of_nonneg_left (shiftRow_dist_le c i t v w) K.2)
  · simpa only [mem_closedBall, dist_zero_right (shiftRow c i t v)] using
      (shiftRow_norm_le c i t v).trans hv
  · simpa only [mem_closedBall, dist_zero_right (shiftRow c i t w)] using
      (shiftRow_norm_le c i t w).trans hw

theorem jetRhs_time {m} (c : State m) {f : State m → State m}
    (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (v : JetSpace m) :
    Continuous (fun t ↦ jetRhs c f hf h0 t v) := by
  obtain ⟨K, hK⟩ := jetMap_ball_lip hf ‖v‖
  apply continuous_pi
  intro i
  exact (composeRow_lip hf h0 hK i).continuousOn.comp_continuous (continuous_shiftRow c i v)
    (fun t ↦ mem_closedBall.mpr ((dist_zero_right (shiftRow c i t v)).le.trans
      (shiftRow_norm_le c i t v)))

@[simp] theorem jetRhs_zero {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (t : ℝ) : jetRhs c f hf h0 t 0 = 0 := by
  funext i
  apply Subtype.ext
  apply Prod.ext
  · ext x
    change (jetMap f (sample (shiftRow c i t 0) x)).1 i = 0
    rw [shiftRow_zero, sample_zero, jetMap_zero h0]
    rfl
  · ext x
    change (jetMap f (sample (shiftRow c i t 0) x)).2 i = 0
    rw [shiftRow_zero, sample_zero, jetMap_zero h0]
    rfl

/-- Local transport evolution in the spatial C¹ norm for any smooth pointwise source that
vanishes at zero. The profile curve and its derivative live in the closed derivative graph. -/
theorem local_jet_comoving {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (v₀ : JetSpace m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧
      ∀ t ∈ Icc 0 δ, HasDerivWithinAt v (jetRhs c f hf h0 t (v t)) (Icc 0 δ) t := by
  let M : ℝ≥0 := ‖v₀‖₊+1
  obtain ⟨K, hK⟩ := jetMap_ball_lip hf (M : ℝ)
  let L : ℝ≥0 := K*M
  let δ : ℝ := 1 / ((L : ℝ)+1)
  have hδ : 0 < δ := one_div_pos.mpr (by positivity)
  let t₀ : Icc 0 δ := ⟨0, le_rfl, hδ.le⟩
  have hs : closedBall v₀ (1:ℝ) ⊆ closedBall 0 (M:ℝ) := by
    intro v hv
    apply mem_closedBall.mpr
    calc dist v 0 ≤ dist v v₀ + dist v₀ 0 := dist_triangle _ _ _
         _ ≤ 1 + ‖v₀‖ := add_le_add (mem_closedBall.mp hv) (dist_zero_right v₀).le
         _ = _ := by change 1 + ‖v₀‖ = ‖v₀‖+1; ring
  have hpl : IsPicardLindelof (jetRhs c f hf h0) t₀ v₀ 1 0 L K := by
    constructor
    · intro t ht
      exact (jetRhs_ball_lip c hf h0 hK t).mono hs
    · intro v hv
      exact (jetRhs_time c hf h0 v).continuousOn
    · intro t ht v hv
      have hm := mem_closedBall.mp (hs hv)
      have hz : (0 : JetSpace m) ∈ closedBall 0 (M:ℝ) := mem_closedBall_self M.2
      have hb := (jetRhs_ball_lip c hf h0 hK t).dist_le_mul v (hs hv) 0 hz
      rw [jetRhs_zero, dist_zero_right (jetRhs c f hf h0 t v), dist_zero_right v] at hb
      rw [dist_zero_right v] at hm
      exact hb.trans (mul_le_mul_of_nonneg_left hm K.2)
    · change (L : ℝ) * max (δ - 0) (0 - 0) ≤ (1 : ℝ)-0
      simp only [sub_zero, max_eq_left hδ.le]
      change (L : ℝ) * (1 / ((L : ℝ) + 1)) ≤ 1
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
  exact ⟨δ, hδ, hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀⟩

end MajdaGradientBlowup.Transport
