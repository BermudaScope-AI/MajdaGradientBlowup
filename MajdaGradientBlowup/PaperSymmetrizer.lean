import MajdaGradientBlowup.CoefficientBounds
import Mathlib.Data.Finset.Max

noncomputable section

open Set
open scoped BigOperators

namespace MajdaGradientBlowup.PaperSymmetrizer

/-- The maximum-coordinate norm is bounded by the quadratic Euclidean sum. -/
private theorem norm_sq_le_dot (v : V) : ‖v‖ ^ 2 ≤ dotProduct v v := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin 3 ↦ |v i|) Finset.univ_nonempty
  have hn : ‖v‖ ≤ |v i| := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hmax j (Finset.mem_univ j)
  have hs : ‖v‖ ^ 2 ≤ (v i) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg v) hn 2
  have hsum : (v i) ^ 2 ≤ ∑ j : Fin 3, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  exact hs.trans (by simpa only [dotProduct, pow_two] using hsum)

/-- A global positive lower bound for the paper's concrete choice S = Lᵀ L.
The norm is the maximum norm used throughout the construction. -/
theorem uniform_positive :
    ∃ a : ℝ, 0 < a ∧ ∀ U v : V,
      a * ‖v‖ ^ 2 ≤ dotProduct v ((Geometry.symmetrizer U).mulVec v) := by
  refine ⟨1 / 144, by norm_num, ?_⟩
  intro U v
  let Y := Geometry.chartEquiv.symm U
  let L : Geometry.Mat := (Geometry.coeff Y).L
  let R : Geometry.Mat := (Geometry.coeff Y).J * (Geometry.coeff Y).Rhat
  have hr : (Geometry.coeff Y).r ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (Geometry.chart_r_bounds Y).1)
  have hLR : L * R = 1 := Geometry.Coeff.left_right_physical _ hr
  have hRL : R * L = 1 := mul_eq_one_comm.mp hLR
  have hn : ‖v‖ ≤ 12 * ‖L.mulVec v‖ := by
    have h := Bounds.right_bound Y (L.mulVec v)
    change ‖R.mulVec (L.mulVec v)‖ ≤ 12 * ‖L.mulVec v‖ at h
    rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec] at h
    exact h
  have hs : ‖v‖ ^ 2 ≤ 144 * ‖L.mulVec v‖ ^ 2 := by
    calc
      _ ≤ (12 * ‖L.mulVec v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hn 2
      _ = _ := by ring
  have hg : dotProduct v ((Geometry.symmetrizer U).mulVec v) =
      dotProduct (L.mulVec v) (L.mulVec v) := by
    change dotProduct v ((L.transpose * L).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  rw [hg]
  nlinarith [norm_sq_le_dot (L.mulVec v)]

end MajdaGradientBlowup.PaperSymmetrizer
