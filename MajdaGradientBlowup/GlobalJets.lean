import MajdaGradientBlowup.FiniteODE
import MajdaGradientBlowup.TransportJets

open Set Metric
open scoped Topology NNReal ContDiff

noncomputable section

namespace MajdaGradientBlowup.Transport

/-- A globally Lipschitz pointwise source controls its induced jet *growth* with
the same constant, although the jet map need only be locally Lipschitz. -/
theorem jetMap_growth {m} {f : State m → State m} {K : ℝ≥0}
    (hf : LipschitzWith K f) (h0 : f 0 = 0) (z : Jet m) : ‖jetMap f z‖ ≤ K*‖z‖ := by
  apply max_le
  · have h := hf.dist_le_mul z.1 0
    rw [h0, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) K.2)
  · exact ((fderiv ℝ f z.1).le_opNorm z.2).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) (le_max_right _ _) (norm_nonneg _) K.2)

theorem jetRhs_growth {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) {K : ℝ≥0} (hg : ∀ z, ‖jetMap f z‖ ≤ K*‖z‖) (t : ℝ) (v : JetSpace m) :
    ‖jetRhs c f hf h0 t v‖ ≤ K*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.2 (norm_nonneg _))).2
  intro i
  have hb (x : ℝ) : ‖jetMap f (sample (shiftRow c i t v) x)‖ ≤ K*‖v‖ :=
    (hg _).trans (mul_le_mul_of_nonneg_left
      ((sample_norm _ x).trans (shiftRow_norm_le c i t v)) K.2)
  change max ‖(jetRhs c f hf h0 t v i).val.1‖ ‖(jetRhs c f hf h0 t v i).val.2‖ ≤ _
  apply max_le
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
    apply ciSup_le
    intro x
    exact (norm_le_pi_norm _ i).trans ((le_max_left _ _).trans (hb x))
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
    apply ciSup_le
    intro x
    exact (norm_le_pi_norm _ i).trans ((le_max_right _ _).trans (hb x))

theorem finite_jet_comoving {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) {K : ℝ≥0} (hK : LipschitzWith K f) (v₀ : JetSpace m) (S : ℝ) (hS : 0 < S) :
    ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt v (jetRhs c f hf h0 t (v t)) (Icc 0 S) t := by
  apply finite_horizon (jetRhs c f hf h0) K (jetRhs_growth c hf h0 (jetMap_growth hK h0))
    (jetRhs_time c hf h0) _ S hS v₀
  intro B
  obtain ⟨J,hJ⟩ := jetMap_ball_lip hf (B:ℝ)
  exact ⟨J, jetRhs_ball_lip c hf h0 hJ⟩

theorem compact_source_comoving {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (hsupp : HasCompactSupport f) (v₀ : JetSpace m) (S : ℝ) (hS : 0 < S) :
    ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt v (jetRhs c f hf h0 t (v t)) (Icc 0 S) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf (by norm_num)
  exact finite_jet_comoving c hf h0 hK v₀ S hS

theorem compact_source_open {m} (c : State m) {f : State m → State m}
    (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (hsupp : HasCompactSupport f)
    (v₀ : JetSpace m) (S : ℝ) (hS : 0 < S) :
    ∃ a : ℝ, a < 0 ∧ ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧
      ∀ t ∈ Ioo a (S+1), HasDerivAt v (jetRhs c f hf h0 t (v t)) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf (by norm_num)
  apply finite_horizon_open (jetRhs c f hf h0) K (jetRhs_growth c hf h0 (jetMap_growth hK h0))
    (jetRhs_time c hf h0) _ S hS v₀
  intro B
  obtain ⟨J,hJ⟩ := jetMap_ball_lip hf (B:ℝ)
  exact ⟨J, jetRhs_ball_lip c hf h0 hJ⟩

end MajdaGradientBlowup.Transport
