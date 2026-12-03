import MajdaGradientBlowup.Unshift
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open Set Filter Metric
open scoped ZeroAtInfty Topology BoundedContinuousFunction

namespace MajdaGradientBlowup.Transport

/-- Assemble finitely many bounded continuous scalar functions into a bounded vector function. -/
def packBCF {m} (u : Fin m → ℝ →ᵇ ℝ) : ℝ →ᵇ State m :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x i ↦ u i x)
    (continuous_pi fun i ↦ (u i).continuous) ‖u‖ (fun x ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
        ((u i).norm_coe_le_norm x).trans (norm_le_pi_norm u i))

theorem packBCF_lip {m} : LipschitzWith 1 (packBCF (m := m)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [NNReal.coe_one, one_mul]
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro x
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := u i) (g := v i) x).trans (dist_le_pi_dist u v i)

def coordBCF {m} (u : ℝ →ᵇ State m) (i : Fin m) : ℝ →ᵇ ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).compLeftContinuousBounded ℝ u

theorem coordBCF_continuous {m} (i : Fin m) : Continuous (fun u : ℝ →ᵇ State m ↦ coordBCF u i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).compLeftContinuousBounded ℝ).continuous

private theorem shift_joint : Continuous (fun q : ℝ × SpatialC1 ↦ shiftC1 q.1 q.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 (fun _ ↦ ?_) (fun v ↦ continuous_shiftC1 v)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simpa only [NNReal.coe_one, one_mul] using shiftC1_dist_le _ u v

private theorem shifted_curve_cont {m} (c : State m) (v : ℝ → JetSpace m) {I : Set ℝ}
    (hv : ContinuousOn v I) (i : Fin m) :
    ContinuousOn (fun t ↦ shiftC1 (-c i*t) (v t i)) I :=
  shift_joint.comp_continuousOn ((continuousOn_const.mul continuousOn_id).prodMk
    ((continuous_apply i).comp_continuousOn hv))

/-- The actual unshifted values as a time curve in the spatial supremum norm. -/
def unshiftBCF {m} (c : State m) (v : ℝ → JetSpace m) (t : ℝ) : ℝ →ᵇ State m :=
  packBCF fun i ↦ (shiftC1 (-c i*t) (v t i)).val.1.toBCF

/-- The actual spatial derivatives as a time curve in the spatial supremum norm. -/
def unshiftSlopeBCF {m} (c : State m) (v : ℝ → JetSpace m) (t : ℝ) : ℝ →ᵇ State m :=
  packBCF fun i ↦ (shiftC1 (-c i*t) (v t i)).val.2.toBCF

theorem unshiftBCF_apply {m} (c : State m) (v : ℝ → JetSpace m) (t x : ℝ) :
    unshiftBCF c v t x = unshift c v (t,x) := by
  ext i
  change (v t i).val.1 (x + -c i*t) = (v t i).val.1 (x - c i*t)
  rw [neg_mul, sub_eq_add_neg]

theorem unshiftSlopeBCF_apply {m} (c : State m) (v : ℝ → JetSpace m) (t x : ℝ) (i : Fin m) :
    unshiftSlopeBCF c v t x i = deriv (fun y ↦ unshift c v (t,y) i) x := by
  rw [(unshift_space c v t x i).deriv]
  change (v t i).val.2 (x + -c i*t) = (v t i).val.2 (x - c i*t)
  rw [neg_mul, sub_eq_add_neg]

theorem unshiftBCF_continuousOn {m} (c : State m) {v : ℝ → JetSpace m} {I : Set ℝ}
    (hv : ContinuousOn v I) : ContinuousOn (unshiftBCF c v) I := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (ZeroAtInftyContinuousMap.isometry_toBCF (α := ℝ) (β := ℝ)).continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn (shifted_curve_cont c v hv i)).fst)

theorem unshiftSlopeBCF_continuousOn {m} (c : State m) {v : ℝ → JetSpace m} {I : Set ℝ}
    (hv : ContinuousOn v I) : ContinuousOn (unshiftSlopeBCF c v) I := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (ZeroAtInftyContinuousMap.isometry_toBCF (α := ℝ) (β := ℝ)).continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn (shifted_curve_cont c v hv i)).snd)

end MajdaGradientBlowup.Transport
