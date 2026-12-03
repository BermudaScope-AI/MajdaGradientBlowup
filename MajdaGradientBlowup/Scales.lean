import MajdaGradientBlowup.Statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time and space rescaling and separation of the packets in Section 5. -/

namespace MajdaGradientBlowup
namespace Scales

noncomputable section

open Filter
open scoped Topology

def scale (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)

theorem scale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scale n := by
  have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact div_pos this (by positivity)

theorem scale_lt_one (n : ℕ) : scale n < 1 := by
  unfold scale
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem half_le_scale {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ scale n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold scale
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- Physical times up to 1 use only the controlled internal interval [0,S_n]. -/
theorem internal_time_mem {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    scale n * t ∈ Set.Icc 0 (scale n) := by
  have hs := (scale_pos hn).le
  exact ⟨mul_nonneg hs ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hs⟩

/-- The same factor multiplies both derivatives of a rescaled conservation law, componentwise. -/
theorem scaled_conservation_component (U Q : ℝ → ℝ → ℝ) (s c t x a b : ℝ)
    (ht : HasDerivAt (fun r ↦ U r (s * (x - c))) a (s * t))
    (hx : HasDerivAt (fun y ↦ Q (s * t) y) b (s * (x - c))) (hab : a + b = 0) :
    HasDerivAt (fun r ↦ U (s * r) (s * (x - c))) (a * s) t ∧
    HasDerivAt (fun y ↦ Q (s * t) (s * (y - c))) (b * s) x ∧
    a * s + b * s = 0 := by
  have h₁ : HasDerivAt (fun r : ℝ ↦ s * r) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have h₂ : HasDerivAt (fun y : ℝ ↦ s * (y - c)) s x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul s
  exact ⟨ht.comp t h₁, hx.comp x h₂, by rw [← add_mul, hab, zero_mul]⟩

/-- In the field space of the main statement, rescaling also preserves the right time derivative
at t=0. Here Q is the flux evaluated on the field. -/
theorem scaled_conservation_within {m : ℕ} (U Q : Field m) {s : ℝ} (hs : 0 ≤ s) (c t x : ℝ)
    (a b : State m)
    (ht : HasDerivWithinAt (fun r ↦ U r (s * (x - c))) a (Set.Ici 0) (s * t))
    (hx : HasDerivAt (fun y ↦ Q (s * t) y) b (s * (x - c))) (hab : a + b = 0) :
    HasDerivWithinAt (fun r ↦ U (s * r) (s * (x - c))) (s • a) (Set.Ici 0) t ∧
    HasDerivAt (fun y ↦ Q (s * t) (s * (y - c))) (s • b) x ∧
    s • a + s • b = 0 := by
  have h₁ : HasDerivAt (fun r : ℝ ↦ s * r) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have h₂ : HasDerivAt (fun y : ℝ ↦ s * (y - c)) s x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul s
  exact ⟨ht.scomp t h₁.hasDerivWithinAt (fun _ hy ↦ mul_nonneg hs hy), hx.scomp x h₂,
    by rw [← smul_add, hab, smul_zero]⟩

/-- A uniform upper bound on every truncated strip after the scaling. -/
theorem scaled_upper (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    scale n / (1 - scale n * t) ≤ 1 / (1 - t) := by
  have hst : scale n * t ≤ t := by
    simpa using mul_le_mul_of_nonneg_right (scale_lt_one n).le ht₀
  have h₁ : 0 < 1 - scale n * t := by linarith
  have h₂ : 0 < 1 - t := by linarith
  exact (div_le_div_iff₀ h₁ h₂).2 (by nlinarith [scale_lt_one n])

/-- The lower bound supplied by a packet at its center at physical time t. -/
def centerLower (n : ℕ) (t : ℝ) : ℝ :=
  scale n * ((32 / (1 - scale n * t) - 1) / 6)

/-- At fixed physical time, the lower bound approaches the one appearing in (1). -/
theorem centerLower_tendsto {t : ℝ} (ht : t < 1) :
    Tendsto (fun n ↦ centerLower n t) atTop (𝓝 ((32 / (1 - t) - 1) / 6)) := by
  have hs : Tendsto scale atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hd : Tendsto (fun n ↦ 1 - scale n * t) atTop (𝓝 (1 - t)) := by
    simpa using (tendsto_const_nhds.sub (hs.mul (tendsto_const_nhds (x := t))))
  have hr := (tendsto_const_nhds (x := (32 : ℝ))).div hd (by linarith : 1 - t ≠ 0)
  simpa [centerLower] using
    hs.mul ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const 6)

private def lowerAsFunction (t s : ℝ) : ℝ := (32*s/(1-s*t) - s)/6

private theorem lowerAsFunction_derivative {t s : ℝ} (hd : 1-s*t ≠ 0) :
    HasDerivAt (lowerAsFunction t) ((32/(1-s*t)^2-1)/6) s := by
  have hn : HasDerivAt (fun r : ℝ ↦ 32*r) 32 s := by
    simpa using (hasDerivAt_id s).const_mul (32:ℝ)
  have hden : HasDerivAt (fun r : ℝ ↦ 1-r*t) (-t) s := by
    simpa [Pi.sub_def] using (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).mul_const t)
  have h := ((hn.fun_div hden hd).sub (hasDerivAt_id s)).div_const 6
  have hnum : 32 * (1-s*t) - 32*s*(-t) = (32:ℝ) := by ring
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa only [hnum, Pi.sub_def, id_eq, lowerAsFunction, smul_eq_mul] using h

private theorem lowerAsFunction_strictMono {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1) :
    StrictMonoOn (lowerAsFunction t) (Set.Icc 0 1) := by
  have hd {s : ℝ} (hs : s ∈ Set.Icc 0 1) : 0 < 1-s*t := by
    have h := mul_le_mul_of_nonneg_right hs.2 ht₀
    linarith only [h,ht]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun s hs ↦ (lowerAsFunction_derivative (hd hs).ne').continuousAt.continuousWithinAt
  · intro s hs
    have hm := interior_subset hs
    rw [(lowerAsFunction_derivative (hd hm).ne').deriv]
    have hden := hd hm
    have hle : 1-s*t ≤ 1 := by linarith [mul_nonneg hm.1 ht₀]
    have hsq : (1-s*t)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (by linarith : 0 ≤ 1+(1-s*t))]
    have hlo : (32:ℝ) ≤ 32/(1-s*t)^2 :=
      (le_div_iff₀ (pow_pos hden 2)).mpr (by nlinarith only [hsq])
    linarith only [hlo]

private theorem scale_strict (n k : ℕ) (h : n < k) : scale n < scale k := by
  unfold scale
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have h' : (n:ℝ) < k := by exact_mod_cast h
  nlinarith only [h']

private theorem centerLower_eq_eval (n : ℕ) (t : ℝ) :
    centerLower n t = lowerAsFunction t (scale n) := by
  unfold centerLower lowerAsFunction
  ring

/-- The increasing sequence in the manuscript's lower-bound lemma, including
its value as a supremum. Both claims use the actual scales of the fixed datum. -/
theorem centerLower_monotone_and_sup {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1) :
    StrictMono (fun k : ℕ ↦ centerLower (k+1) t) ∧
      (∀ k : ℕ, centerLower (k+1) t < (32/(1-t)-1)/6) ∧
      (⨆ k : ℕ, centerLower (k+1) t) = (32/(1-t)-1)/6 := by
  have h := lowerAsFunction_strictMono ht₀ ht
  have hmem (k : ℕ) : scale (k+1) ∈ Set.Icc 0 1 :=
    ⟨(scale_pos (by omega)).le, (scale_lt_one _).le⟩
  have hmono : StrictMono (fun k : ℕ ↦ centerLower (k+1) t) := by
    intro n k hnk
    change centerLower (n+1) t < centerLower (k+1) t
    rw [centerLower_eq_eval, centerLower_eq_eval]
    exact h (hmem n) (hmem k) (scale_strict _ _ (by omega))
  have hlt (k : ℕ) : centerLower (k+1) t < (32/(1-t)-1)/6 := by
    rw [centerLower_eq_eval]
    simpa only [lowerAsFunction, mul_one, one_mul] using
      h (hmem k) (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) (scale_lt_one _)
  refine ⟨hmono, hlt, ?_⟩
  have hb : BddAbove (Set.range fun k : ℕ ↦ centerLower (k+1) t) :=
    ⟨_, Set.range_subset_iff.mpr fun k ↦ (hlt k).le⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono.monotone hb)
    ((centerLower_tendsto ht).comp (tendsto_add_atTop_nat 1))

/-- An actual packet index attains any strict lower threshold below the limiting bound. -/
theorem exists_centerLower_gt {t B : ℝ} (ht : t < 1) (hB : B < (32 / (1 - t) - 1) / 6) :
    ∃ n : ℕ, 1 ≤ n ∧ B < centerLower n t := by
  exact ((eventually_ge_atTop (1 : ℕ)).and
    ((centerLower_tendsto ht).eventually (lt_mem_nhds hB))).exists

theorem index_le_centerLower (n : ℕ) : (n : ℝ) ≤ centerLower n (scale n) := by
  let z : ℝ := n
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have h₁ : 0 < z + 1 := by linarith
  have h₂ : 0 < 2 * z + 1 := by linarith
  have h₃ : 1 - z / (z + 1) * (z / (z + 1)) = (2 * z + 1) / (z + 1)^2 := by
    field_simp
    ring
  change z ≤ z / (z + 1) * ((32 / (1 - z / (z + 1) * (z / (z + 1))) - 1) / 6)
  rw [h₃]
  have hform : z / (z + 1) * ((32 / ((2 * z + 1) / (z + 1)^2) - 1) / 6) =
      z * (32 * (z + 1)^2 - (2 * z + 1)) / (6 * (z + 1) * (2 * z + 1)) := by
    field_simp
  rw [hform, le_div_iff₀ (show 0 < 6 * (z + 1) * (2 * z + 1) by positivity)]
  nlinarith [mul_nonneg (sq_nonneg z) hz, sq_nonneg z]

/-- A finite witness for each proposed bound M; physical time is chosen to equal S_n. -/
theorem diagonal_witness (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < scale n ∧ scale n < 1 ∧ M < centerLower n (scale n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hn : 1 ≤ k + 1 := by omega
  refine ⟨k + 1, hn, scale_pos hn, scale_lt_one _, ?_⟩
  have h : M < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact h.trans_le (index_le_centerLower _)

def packetBand (n : ℕ) : Set ℝ := Set.Icc (20 * (n : ℝ) - 7) (20 * (n : ℝ) + 7)

theorem scaled_support_radius {n : ℕ} (hn : 1 ≤ n) {t x : ℝ} (ht : t ≤ 1)
    (hx : |scale n * (x - 20 * n)| ≤ 3 + scale n * t) : x ∈ packetBand n := by
  have hs := scale_pos hn
  have ht' : scale n * t ≤ scale n := by
    simpa using mul_le_mul_of_nonneg_left ht hs.le
  have ha : |x - 20 * n| ≤ 7 := by
    rw [abs_mul, abs_of_pos hs] at hx
    apply (le_of_mul_le_mul_left ?_ hs)
    nlinarith [half_le_scale hn]
  exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩

theorem packetBand_disjoint {n m : ℕ} (hne : n ≠ m) : Disjoint (packetBand n) (packetBand m) := by
  apply Set.disjoint_left.2
  intro x hxn hxm
  have hn₁ := hxn.1
  have hn₂ := hxn.2
  have hm₁ := hxm.1
  have hm₂ := hxm.2
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith

/-- A neighborhood of each spatial point meets at most finitely many scaled packets. -/
theorem packetBand_locallyFinite : LocallyFinite packetBand := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 8)
  refine ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
  refine (Finset.range N).finite_toSet.subset ?_
  intro n hn
  obtain ⟨y, hy, hyx⟩ := hn
  have hy₁ := hy.1
  have hy₂ : y < x + 1 := hyx
  change 20 * (n : ℝ) - 7 ≤ y at hy₁
  change n ∈ Finset.range N
  apply Finset.mem_range.2
  have hn' : (n : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hn'

/-- The statement file uses zero-based packet indices; the paper uses indices starting at 1. -/
theorem scale_succ_eq (k : ℕ) : scale (k + 1) = MajdaGradientBlowup.scale k := by
  unfold scale MajdaGradientBlowup.scale
  push_cast
  ring_nf

theorem packetBand_succ_eq (k : ℕ) :
    packetBand (k + 1) = Set.Icc (center k - 7) (center k + 7) := by
  simp [packetBand, center, Nat.cast_add, Nat.cast_one]

theorem actual_bands_locallyFinite :
    LocallyFinite (fun k ↦ Set.Icc (center k - 7) (center k + 7)) := by
  simpa only [Function.comp_def, packetBand_succ_eq] using
    packetBand_locallyFinite.comp_injective (g := fun k : ℕ ↦ k + 1) Nat.succ_injective

theorem threshold_at_actual_centers {m : ℕ} {u : Field m} {t B : ℝ}
    (ht : t < 1) (hB : B < (32 / (1 - t) - 1) / 6)
    (h : ∀ k, centerLower (k + 1) t ≤ ‖deriv (u t) (center k)‖) :
    ∃ x : ℝ, B < ‖deriv (u t) x‖ := by
  obtain ⟨n, hn, hb⟩ := exists_centerLower_gt ht hB
  cases n with
  | zero => omega
  | succ k => exact ⟨center k, hb.trans_le (h k)⟩

/-- Each selected frequency is exactly at the packet theorem's threshold. -/
theorem actual_frequency (k : ℕ) :
    0 < freqParam k ∧ freqParam k = (1 / 3106368 : ℝ) * (1 - MajdaGradientBlowup.scale k)^326402 := by
  have h : 1 - MajdaGradientBlowup.scale k = ((k : ℝ) + 2)⁻¹ := by
    unfold MajdaGradientBlowup.scale
    field_simp
    ring
  constructor
  · unfold freqParam
    positivity
  · rw [h]
    rfl

/-- Any field satisfying all the finite diagonal center bounds violates Li's strip estimate. -/
theorem no_stripBound_of_center_estimates {m : ℕ} {u : Field m}
    (h : ∀ k, centerLower (k + 1) (MajdaGradientBlowup.scale k) ≤
      ‖deriv (u (MajdaGradientBlowup.scale k)) (center k)‖) :
    ¬ StripBound (fun t x ↦ deriv (u t) x) 1 1 := by
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn, ht₀, ht₁, hc⟩ := diagonal_witness C
  cases n with
  | zero => omega
  | succ k =>
    rw [scale_succ_eq] at ht₀ ht₁ hc
    have hT : MajdaGradientBlowup.scale k ∈ Set.Ioo 0 (min (1 : ℝ) 1) := by
      simpa using And.intro ht₀ ht₁
    exact (hc.trans_le (h k)).not_ge (hC _ hT _ ⟨ht₀.le, le_rfl⟩ (center k))

end
end Scales
end MajdaGradientBlowup
