import MajdaGradientBlowup.Statement
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section

open Set Filter Metric
open scoped ZeroAtInfty Topology NNReal

namespace MajdaGradientBlowup.Transport

abbrev Profiles (m : ℕ) := Fin m → C₀(ℝ, ℝ)

def shift (a : ℝ) (v : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) :=
  v.comp (Homeomorph.addRight a).toCocompactMap

@[simp] theorem shift_apply (a x : ℝ) (v : C₀(ℝ, ℝ)) : shift a v x = v (x+a) := rfl

private theorem eval_dist (v w : C₀(ℝ, ℝ)) (x : ℝ) : dist (v x) (w x) ≤ dist v w :=
  BoundedContinuousFunction.dist_coe_le_dist (f := v.toBCF) (g := w.toBCF) x

private theorem map_dist_le {v w : C₀(ℝ, ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, dist (v x) (w x) ≤ r) : dist v w ≤ r :=
  (BoundedContinuousFunction.dist_le (f := v.toBCF) (g := w.toBCF) hr).2 h

/-- Strong continuity of translations on profiles vanishing at spatial infinity. -/
theorem continuous_shift (v : C₀(ℝ, ℝ)) : Continuous (fun a ↦ shift a v) := by
  apply Metric.continuous_iff.mpr
  intro a ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous v) (ε/2) (half_pos hε)
  refine ⟨δ, hδ, fun b hb ↦ lt_of_le_of_lt (map_dist_le (le_of_lt (half_pos hε)) ?_)
    (half_lt_self hε)⟩
  intro x
  apply le_of_lt (hd ?_)
  simpa using hb

def shifted {m : ℕ} (c : State m) (t : ℝ) (v : Profiles m) (i : Fin m) (x : ℝ) : State m :=
  fun j ↦ shift ((c i-c j)*t) (v j) x

private theorem shifted_dist {m} (c : State m) (t : ℝ) (i : Fin m) (x : ℝ)
    (v w : Profiles m) : dist (shifted c t v i x) (shifted c t w i x) ≤ dist v w := by
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  exact (eval_dist (v j) (w j) _).trans (dist_le_pi_dist v w j)

/-- The comoving right-hand side of the diagonal semilinear transport system. -/
def rhs {m : ℕ} (c : State m) (f : State m → State m) (hf : Continuous f)
    (hf0 : f 0 = 0) (t : ℝ) (v : Profiles m) : Profiles m := fun i ↦
  { toFun := fun x ↦ f (shifted c t v i x) i
    continuous_toFun := (continuous_apply i).comp <| hf.comp <|
      continuous_pi fun j ↦ (shift ((c i-c j)*t) (v j)).continuous
    zero_at_infty' := by
      have h : Tendsto (shifted c t v i) (cocompact ℝ) (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j ↦ zero_at_infty (shift ((c i-c j)*t) (v j))
      simpa only [Function.comp_def, hf0, Pi.zero_apply] using
        (((continuous_apply i).comp hf).continuousAt (x := 0)).tendsto.comp h }

theorem rhs_lipschitz {m} (c : State m) {f : State m → State m} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) (t : ℝ) :
    LipschitzWith K (rhs c f hf.continuous hf0 t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro v w
  apply (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2
  intro i
  apply map_dist_le (mul_nonneg K.2 dist_nonneg)
  intro x
  exact (dist_le_pi_dist _ _ i).trans ((hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (shifted_dist c t i x v w) K.2))

theorem rhs_continuous_time {m} (c : State m) {f : State m → State m} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) (v : Profiles m) :
    Continuous (fun t ↦ rhs c f hf.continuous hf0 t v) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun t : ℝ ↦ fun j : Fin m ↦ shift ((c i-c j)*t) (v j)) :=
    continuous_pi fun j ↦ (continuous_shift (v j)).comp (continuous_const.mul continuous_id)
  have hrow := ((continuous_apply i).comp (rhs_lipschitz (0 : State m) hf hf0 0).continuous).comp hc
  apply hrow.congr
  intro t
  ext x
  change f (fun j ↦ v j ((x + (0-0)*0) + (c i-c j)*t)) i =
    f (fun j ↦ v j (x+(c i-c j)*t)) i
  simp

theorem rhs_zero {m} (c : State m) {f : State m → State m} (hf : Continuous f)
    (hf0 : f 0 = 0) (t : ℝ) : rhs c f hf hf0 t 0 = 0 := by
  ext i x
  change f (fun j ↦ (0 : C₀(ℝ, ℝ)) (x + (c i-c j)*t)) i = 0
  change f 0 i = 0
  rw [hf0]
  rfl

/-- Local integral curves of the *actual* comoving transport field, in the spatial supremum norm.
This statement supplies continuous profiles. Spatial classical regularity is a separate theorem. -/
theorem local_comoving {m} (c : State m) {f : State m → State m} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) (v₀ : Profiles m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ v : ℝ → Profiles m, v 0 = v₀ ∧
      ∀ t ∈ Icc 0 δ, HasDerivWithinAt v (rhs c f hf.continuous hf0 t (v t)) (Icc 0 δ) t := by
  let L : ℝ≥0 := K * (‖v₀‖₊ + 1)
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ : 0 < δ := one_div_pos.mpr (by positivity)
  let t₀ : Icc 0 δ := ⟨0, le_rfl, hδ.le⟩
  have hpl : IsPicardLindelof (rhs c f hf.continuous hf0) t₀ v₀ 1 0 L K := by
    constructor
    · intro t ht
      exact (rhs_lipschitz c hf hf0 t).lipschitzOnWith
    · intro v hv
      exact (rhs_continuous_time c hf hf0 v).continuousOn
    · intro t ht v hv
      have h1 : dist v v₀ ≤ 1 := mem_closedBall.mp hv
      have h2 : ‖v‖ ≤ ‖v₀‖+1 := by
        calc ‖v‖ = dist v 0 := (dist_zero_right _).symm
             _ ≤ dist v v₀ + dist v₀ 0 := dist_triangle _ _ _
             _ ≤ ‖v₀‖+1 := by rw [dist_zero_right]; linarith
      have hb := (rhs_lipschitz c hf hf0 t).dist_le_mul v 0
      rw [rhs_zero, dist_zero_right, dist_zero_right] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left h2 K.2)
    · change (L : ℝ) * max (δ - 0) (0 - 0) ≤ (1 : ℝ)-0
      simp only [sub_zero, max_eq_left hδ.le]
      change (L : ℝ) * (1 / ((L : ℝ) + 1)) ≤ 1
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
  exact ⟨δ, hδ, hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀⟩

end MajdaGradientBlowup.Transport
