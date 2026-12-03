import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.ThickenedIndicator

open Set Filter Metric
open scoped Topology NNReal

noncomputable section

namespace MajdaGradientBlowup.Transport

variable {E : Type*} [NormedAddCommGroup E]

private def cut (R : ℝ) (x : E) : ℝ :=
  (thickenedIndicator (zero_lt_one : (0 : ℝ) < 1) (closedBall (0:E) R) x : ℝ≥0)

private theorem cut_nonneg (R : ℝ) (x : E) : 0 ≤ cut R x := NNReal.coe_nonneg _

private theorem cut_le (R : ℝ) (x : E) : cut R x ≤ 1 :=
  NNReal.coe_le_coe.mpr (thickenedIndicator_le_one zero_lt_one _ x)

private theorem cut_lip (R : ℝ) : LipschitzWith 1 (cut (E := E) R) := by
  change LipschitzWith 1 (((↑) : ℝ≥0 → ℝ) ∘ thickenedIndicator zero_lt_one (closedBall (0:E) R))
  simpa using NNReal.isometry_coe.lipschitz.comp
    (lipschitzWith_thickenedIndicator (zero_lt_one : (0:ℝ)<1) (closedBall (0:E) R))

private theorem cut_eq_one {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : cut R x = 1 := by
  have hx : x ∈ closedBall (0:E) R := mem_closedBall.mpr ((dist_zero_right x).le.trans h)
  simp [cut, thickenedIndicator_one zero_lt_one _ hx]

private theorem cut_eq_zero {R : ℝ} {x : E} (h : R+1 < ‖x‖) : cut R x = 0 := by
  have hx : x ∉ thickening 1 (closedBall (0:E) R) := by
    intro hh
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hh
    have zz := mem_closedBall.mp hz
    rw [dist_zero_right] at zz
    have hhx := dist_triangle x z 0
    rw [dist_zero_right,dist_zero_right] at hhx
    linarith
  simp [cut, thickenedIndicator_zero zero_lt_one _ hx]

variable [NormedSpace ℝ E]

private theorem cut_growth (f : ℝ → E → E) (K : ℝ≥0)
    (hg : ∀ t v, ‖f t v‖ ≤ K*‖v‖) (R t : ℝ) (v : E) :
    ‖cut R v • f t v‖ ≤ K*‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg R v)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le R v)).trans (hg t v)

private theorem cut_bound (f : ℝ → E → E) (K : ℝ≥0)
    (hg : ∀ t v, ‖f t v‖ ≤ K*‖v‖) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (v : E) :
    ‖cut R v • f t v‖ ≤ K*(R+1) := by
  by_cases h : ‖v‖ ≤ R+1
  · exact (cut_growth f K hg R t v).trans (mul_le_mul_of_nonneg_left h K.2)
  · rw [cut_eq_zero (lt_of_not_ge h), zero_smul, norm_zero]
    positivity

private theorem cut_lip_ball (f : ℝ → E → E) (K : ℝ≥0) (hg : ∀ t v, ‖f t v‖ ≤ K*‖v‖)
    (R : ℝ) (B J : ℝ≥0) (hj : ∀ t, LipschitzOnWith J (f t) (closedBall 0 B)) (t : ℝ) :
    LipschitzOnWith (J+K*B) (fun v ↦ cut R v • f t v) (closedBall 0 B) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hyB : ‖y‖ ≤ (B:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hcut := (cut_lip (E := E) R).dist_le_mul x y
  rw [Real.dist_eq] at hcut
  simp only [NNReal.coe_one,one_mul] at hcut
  have eqn : cut R x • f t x - cut R y • f t y =
      cut R x • (f t x-f t y) + (cut R x-cut R y) • f t y := by
    rw [smul_sub, sub_smul]; abel
  calc dist (cut R x • f t x) (cut R y • f t y) =
        ‖cut R x • (f t x-f t y) + (cut R x-cut R y) • f t y‖ := by rw [dist_eq_norm,eqn]
       _ ≤ _ := norm_add_le _ _
       _ ≤ (J:ℝ)*dist x y + dist x y * ((K:ℝ)*B) := by
         rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (cut_nonneg R x)]
         apply add_le_add
         · exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le R x)).trans
             (by simpa only [dist_eq_norm] using (hj t).dist_le_mul x hx y hy)
         · exact mul_le_mul hcut ((hg t y).trans (mul_le_mul_of_nonneg_left hyB K.2))
             (norm_nonneg _) dist_nonneg
       _ = _ := by push_cast; ring

variable [CompleteSpace E]

/-- Existence on the specified finite interval follows from uniform local Lipschitz bounds
on balls and global linear growth. No global Lipschitz bound on the field is assumed. -/
theorem finite_horizon_open (f : ℝ → E → E) (K : ℝ≥0)
    (hg : ∀ t v, ‖f t v‖ ≤ K*‖v‖) (ht : ∀ v, Continuous (fun t ↦ f t v))
    (hl : ∀ B : ℝ≥0, ∃ J : ℝ≥0, ∀ t, LipschitzOnWith J (f t) (closedBall 0 B))
    (S : ℝ) (hS : 0 < S) (v₀ : E) :
    ∃ a : ℝ, a < 0 ∧ ∃ v : ℝ → E, v 0 = v₀ ∧
      ∀ t ∈ Ioo a (S+1), HasDerivAt v (f t (v t)) t := by
  let T := S+1
  have hT : 1 ≤ T := by dsimp [T]; linarith
  let R : ℝ := ‖v₀‖ * Real.exp (K*T) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let L : ℝ≥0 := ⟨K*(R+1), by positivity⟩
  let A : ℝ≥0 := ⟨(L:ℝ)*T+1, by positivity⟩
  let B : ℝ≥0 := ‖v₀‖₊+A
  obtain ⟨J,hJ⟩ := hl B
  let t₀ : Icc (-1:ℝ) T := ⟨0, by norm_num, by linarith⟩
  have hs : closedBall v₀ (A:ℝ) ⊆ closedBall 0 (B:ℝ) := by
    intro v hv
    apply mem_closedBall.mpr
    calc dist v 0 ≤ dist v v₀ + dist v₀ 0 := dist_triangle _ _ _
         _ ≤ A+‖v₀‖ := add_le_add (mem_closedBall.mp hv) (dist_zero_right v₀).le
         _ = _ := by change (A:ℝ)+‖v₀‖ = ‖v₀‖+A; ring
  have pl : IsPicardLindelof (fun t v ↦ cut R v • f t v) t₀ v₀ A 0 L (J+K*B) := by
    constructor
    · intro t _
      exact (cut_lip_ball f K hg R B J hJ t).mono hs
    · intro v _
      exact (continuous_const.smul (ht v)).continuousOn
    · intro t _ v _
      exact cut_bound f K hg hR t v
    · change (L:ℝ)*max (T-0) (0-(-1)) ≤ (L:ℝ)*T+1-0
      simp only [sub_zero, zero_sub, neg_neg, max_eq_left hT]
      linarith
  obtain ⟨v, hv, hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hc : ContinuousOn v (Icc 0 T) := fun t h ↦
    (hd t ⟨by linarith [h.1], h.2⟩).continuousWithinAt.mono (Icc_subset_Icc_left (by norm_num))
  have hright (t : ℝ) (ht' : t ∈ Ico 0 T) :
      HasDerivWithinAt v (cut R (v t) • f t (v t)) (Ici t) t :=
    (hd t ⟨by linarith [ht'.1], ht'.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht'.2) (Icc_subset_Icc_left (by linarith [ht'.1])))
  have estimate := norm_le_gronwallBound_of_norm_deriv_right_le (K := (K:ℝ)) (ε := 0) hc hright
    (show ‖v 0‖ ≤ ‖v₀‖ by rw [show v 0 = v₀ from hv])
    (fun t _ ↦ by simpa using cut_growth f K hg R t (v t))
  have hpos (t) (htt : t ∈ Icc 0 T) : ‖v t‖ ≤ R := by
    have hm := estimate t htt
    rw [gronwallBound_ε0,sub_zero] at hm
    have ht' := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt.2 K.2)) (norm_nonneg v₀)
    exact hm.trans (ht'.trans (by dsimp [R]; linarith))
  have h0m : (0:ℝ) ∈ Ioo (-1:ℝ) T := ⟨by norm_num, by linarith⟩
  have h0 : ContinuousAt v 0 :=
    ((hd 0 ⟨h0m.1.le, h0m.2.le⟩).hasDerivAt (Icc_mem_nhds h0m.1 h0m.2)).continuousAt
  have hlt : ‖v 0‖ < R := by
    rw [show v 0 = v₀ from hv]
    have hexp : 1 ≤ Real.exp ((K:ℝ)*T) := Real.one_le_exp (mul_nonneg K.2 (by linarith))
    dsimp [R]
    linarith [le_mul_of_one_le_right (norm_nonneg v₀) hexp]
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (h0.norm.tendsto (Iio_mem_nhds hlt))
  refine ⟨-(min δ 1), neg_lt_zero.mpr (lt_min hδ zero_lt_one), v, hv, ?_⟩
  intro t htt
  have htlo : -1 < t := lt_of_le_of_lt (neg_le_neg (min_le_right δ 1)) htt.1
  have hinside : ‖v t‖ ≤ R := by
    by_cases h : 0 ≤ t
    · exact hpos t ⟨h,htt.2.le⟩
    · have hd' : -δ < t := lt_of_le_of_lt (neg_le_neg (min_le_left δ 1)) htt.1
      have hmem : t ∈ ball 0 δ := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg (lt_of_not_ge h)]
        linarith
      exact (hball hmem : ‖v t‖ < R).le
  have hder := (hd t ⟨htlo.le,htt.2.le⟩).hasDerivAt (Icc_mem_nhds htlo htt.2)
  simpa only [cut_eq_one hinside,one_smul] using hder

theorem finite_horizon (f : ℝ → E → E) (K : ℝ≥0)
    (hg : ∀ t v, ‖f t v‖ ≤ K*‖v‖) (ht : ∀ v, Continuous (fun t ↦ f t v))
    (hl : ∀ B : ℝ≥0, ∃ J : ℝ≥0, ∀ t, LipschitzOnWith J (f t) (closedBall 0 B))
    (S : ℝ) (hS : 0 < S) (v₀ : E) :
    ∃ v : ℝ → E, v 0 = v₀ ∧ ∀ t ∈ Icc 0 S,
      HasDerivWithinAt v (f t (v t)) (Icc 0 S) t := by
  obtain ⟨a, ha, v, hv, hd⟩ := finite_horizon_open f K hg ht hl S hS v₀
  exact ⟨v, hv, fun t htt ↦ (hd t ⟨ha.trans_le htt.1, by linarith [htt.2]⟩).hasDerivWithinAt⟩

end MajdaGradientBlowup.Transport
