import MajdaGradientBlowup.Proofs.QuotedTheorem69
import Mathlib.MeasureTheory.Function.L2Space

/-! Equation (EQ): uniform quadratic-form bounds on a compact state set,
followed by integration and summation over the actual Sobolev derivatives. -/

noncomputable section
open MajdaGradientBlowup MeasureTheory Set
open scoped BigOperators

namespace MajdaGradientBlowup.Proofs.PaperRoute

def euclideanSq {m : ℕ} (v : State m) : ℝ := ∑ i, (v i)^2

def stateQuadratic {m : ℕ} (S : CoeffField m) (U v : State m) : ℝ :=
  dotProduct v ((S U).mulVec v)

theorem euclideanSq_nonneg {m : ℕ} (v : State m) : 0 ≤ euclideanSq v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

private theorem sq_le_euclideanSq {m : ℕ} (v : State m) (i : Fin m) :
    (v i)^2 ≤ euclideanSq v :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

private theorem euclideanSq_pos {m : ℕ} {v : State m} (h : v ≠ 0) : 0 < euclideanSq v := by
  by_contra! hz
  apply h
  funext i
  have hv := (sq_le_euclideanSq v i).trans hz
  change v i = 0
  nlinarith

private theorem sq_scale {m : ℕ} (r : ℝ) (v : State m) :
    euclideanSq (r • v) = r^2 * euclideanSq v := by
  simp only [euclideanSq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem quadratic_scale {m : ℕ} (r : ℝ) (S : CoeffField m) (U v : State m) :
    stateQuadratic S U (r • v) = r^2 * stateQuadratic S U v := by
  simp only [stateQuadratic,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

/-- Extremize the quadratic form on the compact product of the state set
and the Euclidean unit sphere. In the nonempty case both constants are actual
positive uniform bounds. Empty products are harmless also for m = 0. -/
theorem compact_quadratic_bounds {m : ℕ} {K : Set (State m)} {S : CoeffField m}
    (hK : IsCompact K) (hc : ∀ i j, ContinuousOn (fun U ↦ S U i j) K)
    (hp : ∀ U ∈ K, (S U).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ U ∈ K, ∀ v,
      a * euclideanSq v ≤ stateQuadratic S U v ∧
        stateQuadratic S U v ≤ b * euclideanSq v := by
  classical
  let B : Set (State m) := {v | euclideanSq v = 1}
  have hsq : Continuous (euclideanSq : State m → ℝ) := by
    unfold euclideanSq
    fun_prop
  have hB : IsCompact B := by
    apply (isCompact_closedBall (0 : State m) 1).of_isClosed_subset
      (isClosed_eq hsq continuous_const)
    intro v hv
    have he : euclideanSq v = 1 := hv
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr (fun i ↦ ?_)
    have hs := sq_le_euclideanSq v i
    rw [he, ← sq_abs] at hs
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v i)]
  let q : State m × State m → ℝ := fun z ↦ stateQuadratic S z.1 z.2
  have cq : ContinuousOn q (K ×ˢ B) := by
    unfold q stateQuadratic Matrix.mulVec dotProduct
    apply continuousOn_finsetSum
    intro i _
    refine (by fun_prop : ContinuousOn (fun z : State m × State m ↦ z.2 i) (K ×ˢ B)).mul ?_
    apply continuousOn_finsetSum
    intro j _
    exact ((hc i j).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)).mul
      (by fun_prop)
  by_cases hne : (K ×ˢ B).Nonempty
  · obtain ⟨w,hw,ha⟩ := (hK.prod hB).exists_isMinOn hne cq
    obtain ⟨z,hz,hb⟩ := (hK.prod hB).exists_isMaxOn hne cq
    have hwpos : 0 < q w := by
      apply (hp w.1 hw.1).dotProduct_mulVec_pos
      intro hzero
      have he : euclideanSq w.2 = 1 := hw.2
      simp [hzero,euclideanSq] at he
    refine ⟨q w,q z,hwpos,hb hw,?_⟩
    intro U hU v
    by_cases hzero : v = 0
    · subst v
      simp [euclideanSq,stateQuadratic]
    have hv := euclideanSq_pos hzero
    let r := (Real.sqrt (euclideanSq v))⁻¹
    have hr : r^2 * euclideanSq v = 1 := by
      dsimp [r]
      rw [inv_pow,Real.sq_sqrt hv.le]
      exact inv_mul_cancel₀ hv.ne'
    have hrpos : 0 < r^2 := by dsimp [r]; positivity
    have hmem : (U,r • v) ∈ K ×ˢ B := ⟨hU, (sq_scale r v).trans hr⟩
    have hlow := ha hmem
    have hhigh := hb hmem
    change q w ≤ stateQuadratic S U (r • v) at hlow
    change stateQuadratic S U (r • v) ≤ q z at hhigh
    rw [quadratic_scale] at hlow hhigh
    constructor
    · apply le_of_mul_le_mul_left _ hrpos
      calc
        r^2 * (q w * euclideanSq v) = q w := by rw [mul_left_comm,hr,mul_one]
        _ ≤ _ := hlow
    · apply le_of_mul_le_mul_left _ hrpos
      calc
        _ ≤ q z := hhigh
        _ = r^2 * (q z * euclideanSq v) := by rw [mul_left_comm,hr,mul_one]
  · refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
    intro U hU v
    have hzero : v = 0 := by
      by_contra hv
      have hs := euclideanSq_pos hv
      let r := (Real.sqrt (euclideanSq v))⁻¹
      have hr : r^2 * euclideanSq v = 1 := by
        dsimp [r]
        rw [inv_pow,Real.sq_sqrt hs.le]
        exact inv_mul_cancel₀ hs.ne'
      exact hne ⟨(U,r • v),hU,(sq_scale r v).trans hr⟩
    subst v
    simp [euclideanSq,stateQuadratic]

/-- Apply the pointwise compact bounds to each spatial derivative in (EE)
and integrate with the Euclidean sum of squares used in the paper. -/
theorem energy_comparison_of_bounds {m k : ℕ} {K : Set (State m)}
    {S : CoeffField m} {u : Field m} {J : SobolevJets.JetFamily m}
    {I : Set ℝ} {t a b : ℝ} (ha : 0 < a)
    (hc : ∀ i j, ContinuousOn (fun U ↦ S U i j) K)
    (hbounds : ∀ U ∈ K, ∀ v, a * euclideanSq v ≤ stateQuadratic S U v ∧
      stateQuadratic S U v ≤ b * euclideanSq v)
    (hweak : SobolevJets.WeakJetFamilyOn u J k I) (ht : t ∈ I)
    (hu : Continuous (u t)) (hrange : ∀ x, u t x ∈ K) :
    a * normHk J k t ^ 2 ≤ SobolevJets.energyWith S u J k t ∧
      SobolevJets.energyWith S u J k t ≤ b * normHk J k t ^ 2 := by
  classical
  have hSq (j : ℕ) (hj : j ≤ k) : Integrable (fun x ↦ euclideanSq (J j t x)) := by
    unfold euclideanSq
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hweak.2.1 t ht j hj i).integrable_sq)
  have hE (j : ℕ) (hj : j ≤ k) :
      Integrable (fun x ↦ stateQuadratic S (u t x) (J j t x)) := by
    apply ((hSq j hj).const_mul b).mono'
    · unfold stateQuadratic Matrix.mulVec dotProduct
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hweak.2.1 t ht j hj i).aestronglyMeasurable.mul
          (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
            (continuousOn_univ.mp
              ((hc i l).comp hu.continuousOn (fun x _ ↦ hrange x))).aestronglyMeasurable.mul
                (hweak.2.1 t ht j hj l).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg]
        · exact (hbounds _ (hrange x) _).2
        · exact (mul_nonneg ha.le (euclideanSq_nonneg _)).trans (hbounds _ (hrange x) _).1
  rw [square_normHk]
  constructor
  · unfold SobolevJets.energyWith SobolevJets.squaredNormOfFamily
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    change a * (∫ x, euclideanSq (J j t x)) ≤ ∫ x, stateQuadratic S (u t x) (J j t x)
    rw [← integral_const_mul]
    exact integral_mono ((hSq j hjk).const_mul a) (hE j hjk)
      (fun x ↦ (hbounds _ (hrange x) _).1)
  · unfold SobolevJets.energyWith SobolevJets.squaredNormOfFamily
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    change (∫ x, stateQuadratic S (u t x) (J j t x)) ≤ b * ∫ x, euclideanSq (J j t x)
    rw [← integral_const_mul]
    exact integral_mono (hE j hjk) ((hSq j hjk).const_mul b)
      (fun x ↦ (hbounds _ (hrange x) _).2)

end MajdaGradientBlowup.Proofs.PaperRoute
