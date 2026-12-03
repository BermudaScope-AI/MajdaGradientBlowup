import MajdaGradientBlowup.Proofs.Sobolev69StandardInputs

/-! Theorem 6.9 assembled from the paper's four derivations. -/

noncomputable section
open MajdaGradientBlowup Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace MajdaGradientBlowup.Proofs.PaperRoute

private theorem compact_time_neighborhood {m k : ℕ} {G K : Set (State m)} {A : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {Tstar : WithTop ℝ}
    (he : CitedUniformSobolevEmbedding) (hG : IsOpen G) (hk : 2 ≤ k)
    (hK : IsCompact K) (hKG : K ⊆ G) (hu : SobolevLifetime G A φ u J k Tstar)
    {t : ℝ} (ht : t ∈ lifetime Tstar) (hrange : ∀ x, u t x ∈ K) :
    ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[Ici 0] t ∧
      Icc a b ⊆ lifetime Tstar ∧
      ∃ K₂ : Set (State m), IsCompact K₂ ∧ K₂ ⊆ G ∧ ∀ s ∈ Icc a b, ∀ x, u s x ∈ K₂ := by
  obtain ⟨f,hf,hfval⟩ := he m k u J (lifetime Tstar) (by omega) hu.1.continuousOn
    hu.2.2.2.1 hu.2.2.2.2
  obtain ⟨d,hd,hdK⟩ := hK.exists_cthickening_subset_open hG hKG
  have hnear : f ⁻¹' Metric.ball (f t) d ∈ 𝓝[lifetime Tstar] t :=
    (hf t ht).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hd)
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hpos : ∃ l : ℝ, t < l ∧ (l : WithTop ℝ) < Tstar := by
    cases Tstar using WithTop.recTopCoe with
    | top => exact ⟨t+1,by linarith,WithTop.coe_lt_top _⟩
    | coe T =>
      have hT : t < T := WithTop.coe_lt_coe.mp ht.2
      exact ⟨(t+T)/2,by linarith,WithTop.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨l,hl,hlT⟩ := hpos
  let r := min (η/2) ((l-t)/2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrη : r < η := (min_le_left _ _).trans_lt (by linarith)
  have hrl : t+r < l := by have := min_le_right (η/2) ((l-t)/2); dsimp [r]; linarith
  let a := max 0 (t-r)
  let b := t+r
  have hta : a ≤ t := max_le ht.1 (by linarith)
  have htb : t < b := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ lifetime Tstar := by
    intro s hs
    exact ⟨(le_max_left _ _).trans hs.1,
      (WithTop.coe_lt_coe.mpr (hs.2.trans_lt hrl)).trans hlT⟩
  refine ⟨a,b,hta.trans_lt htb,⟨hta,htb.le⟩,?_,hsub,
    Metric.cthickening d K,hK.cthickening,hdK,?_⟩
  · rcases eq_or_lt_of_le ht.1 with hzero | ht0
    · have ha : a = 0 := by dsimp [a]; rw [← hzero,max_eq_left]; linarith
      exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb))
        (fun _ hs ↦ ⟨ha ▸ hs.1,hs.2.le⟩)
    · have hat : a < t := max_lt ht0 (by linarith)
      exact mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds hat htb) Ioo_subset_Icc_self)
  · intro s hs x
    have hball : s ∈ Metric.ball t η := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have hlow := (le_max_right 0 (t-r)).trans hs.1
      have hupp : s ≤ t+r := hs.2
      exact ⟨by linarith,by linarith⟩
    have hdist : dist (f s x) (f t x) < d :=
      (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hηsub ⟨hball,hsub hs⟩)
    rw [hfval s (hsub hs) x,hfval t ht x] at hdist
    exact Metric.thickening_subset_cthickening d K
      (Metric.mem_thickening_iff.mpr ⟨u t x,hrange x,hdist⟩)

private theorem estimate_one_jet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w R : H) (M S : H →L[ℝ] H) {C X Y N : ℝ}
    (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hN : 0 ≤ N)
    (hw : ‖w‖ ≤ N) (hM : ‖M‖ ≤ C*(X+Y)) (hS : ‖S‖ ≤ C)
    (hR : ‖R‖ ≤ C*X*N) :
    ⟪w,M w⟫_ℝ - 2*⟪w,S R⟫_ℝ ≤ (C+2*C^2)*(X+Y)*N^2 := by
  have hm : ⟪w,M w⟫_ℝ ≤ C*(X+Y)*N^2 := by
    calc
      _ ≤ ‖⟪w,M w⟫_ℝ‖ := le_abs_self _
      _ ≤ ‖w‖*‖M w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖*(‖M‖*‖w‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
      _ ≤ N*(C*(X+Y)*N) :=
        mul_le_mul hw (mul_le_mul hM hw (norm_nonneg _) (by positivity)) (by positivity) hN
      _ = _ := by ring
  have hf : -⟪w,S R⟫_ℝ ≤ C^2*X*N^2 := by
    calc
      _ ≤ ‖⟪w,S R⟫_ℝ‖ := neg_le_abs _
      _ ≤ ‖w‖*‖S R‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖*(‖S‖*‖R‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
      _ ≤ N*(C*(C*X*N)) :=
        mul_le_mul hw (mul_le_mul hS hR (norm_nonneg _) hC) (by positivity) hN
      _ = _ := by ring
  have hFX : C^2*X*N^2 ≤ C^2*(X+Y)*N^2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) (sq_nonneg _)) (sq_nonneg _)
  linear_combination (norm := ring_nf) hm + 2 * hf + 2 * hFX <;> exact le_rfl

private theorem energy_from_tame_estimates {m k : ℕ} {G : Set (State m)} {A S : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {Tstar : WithTop ℝ}
    {a b : ℝ} (P : SobolevEnergySlab k A S u J a b)
    (hu : SobolevLifetime G A φ u J k Tstar) {t c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (ht : t ∈ lifetime Tstar) (hx : 0 ≤ spatialSup u t) (hy : 0 ≤ temporalSup u t)
    (hcomp : c * normHk J k t ^ 2 ≤ SobolevJets.energyWith S u J k t)
    (hb : ‖P.sOp t‖ ≤ C ∧ ‖P.stOp t + P.bxOp t‖ ≤ C * (spatialSup u t + temporalSup u t) ∧
      ∀ j ≤ k, ‖P.forcing j t‖ ≤ C * spatialSup u t * normHk J k t) :
    (∑ j ∈ Finset.range (k+1), SobolevMollifier.energyRhs P.sOp P.stOp P.bxOp
        (jetVector J j) (P.forcing j) t) ≤
      (((k : ℝ)+1)*(C+2*C^2)/c)*(1+spatialSup u t+temporalSup u t)^2 *
        (1+SobolevJets.energyWith S u J k t) := by
  let N := normHk J k t
  let Z := spatialSup u t + temporalSup u t
  let E := SobolevJets.energyWith S u J k t
  let M := ((k : ℝ)+1)*(C+2*C^2)
  have hz : 0 ≤ Z := add_nonneg hx hy
  have hm : 0 ≤ M := by dsimp [M]; positivity
  have hEN : N^2 ≤ (1+E)/c := (le_div_iff₀ hc).2 (calc
    N^2*c = c*normHk J k t^2 := by simp only [N,mul_comm]
    _ ≤ E := hcomp
    _ ≤ 1+E := by linarith)
  have hnear : Z ≤ (1+Z)^2 := by nlinarith only [hz,sq_nonneg Z]
  calc
    _ ≤ ∑ _j ∈ Finset.range (k+1), (C+2*C^2)*Z*N^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact estimate_one_jet _ _ _ _ hC hx hy (Real.sqrt_nonneg _)
        (jet_norm_le hu.2.2.2.1 ht hjk) hb.2.1 hb.1 (hb.2.2 j hjk)
    _ = M*Z*N^2 := by simp [M]; ring
    _ ≤ M*(1+Z)^2*((1+E)/c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnear hm) hEN (sq_nonneg _) (by positivity)
    _ = _ := by simp only [M,Z,E]; ring

/-- (EEineq) follows from the energy balance, the tame bounds and (EQ). -/
theorem energy_inequality_from_tools (hTools : CitedSobolevEnergyTools)
    (hEmbed : CitedUniformSobolevEmbedding)
    {m k : ℕ} {G K : Set (State m)} {A S : CoeffField m}
    (hcoef : SymmetricCoefficients G A S) (hk : 2 ≤ k) (hK : IsCompact K) (hKG : K ⊆ G)
    {c d : ℝ} (hc : 0 < c)
    (hcmp : ∀ U ∈ K, ∀ v, c * euclideanSq v ≤ stateQuadratic S U v ∧
      stateQuadratic S U v ≤ d * euclideanSq v) :
    ∃ C ≥ 0, ∀ (φ : ℝ → State m) (u : Field m) (J : SobolevJets.JetFamily m)
      (Tstar : WithTop ℝ), SobolevLifetime G A φ u J k Tstar →
      ∀ t ∈ lifetime Tstar, (∀ x, u t x ∈ K) →
      (∃ B : ℝ, ∀ x y, ‖deriv (u t) x‖ + ‖derivWithin (fun s ↦ u s y) (Ici 0) t‖ ≤ B) →
      ∃ D, HasDerivWithinAt (SobolevJets.energyWith S u J k) D (Ici 0) t ∧
        D ≤ C*(1+spatialSup u t+temporalSup u t)^2*(1+SobolevJets.energyWith S u J k t) := by
  obtain ⟨C₁,hC₁,hcoeff⟩ := compact_symmetrizer_bounds hTools.multiplier_norm hcoef hK hKG
  obtain ⟨C₂,hC₂,hforcing⟩ := tame_forcing_on_lifetime hTools.spatial_tame hcoef hk hK hKG
  let C := C₁+C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  refine ⟨((k : ℝ)+1)*(C+2*C^2)/c,by positivity,?_⟩
  intro φ u J Tstar hu t ht hrange hfirst
  obtain ⟨a,b,hab,hmem,hne,hsub,hKslab⟩ :=
    compact_time_neighborhood hEmbed hcoef.1 hk hK hKG hu ht hrange
  obtain ⟨P⟩ := hTools.slab_calculus m G A S hcoef k hk φ u J Tstar hu a b hab hsub hKslab
  obtain ⟨K₂,hK₂,hK₂G,hU₂⟩ := hKslab
  have hslope := compact_transport_spatial_bound hcoef hu hsub hK₂ hK₂G hU₂
    P.spatial_derivative_bounded
  have hkernel := difference_kernel_bound_from_young hTools.kernel_tools hcoef P hu hsub
    P.a_values hslope
  have hode := regularized_sobolev_jet hTools.weak_convolution P hu hab hsub
    P.value_time_test P.a_values P.ax_values
  have hder := energy_identity_on_slab hcoef hu hab hsub P hode hkernel t hmem
  have hx : 0 ≤ spatialSup u t := by
    obtain ⟨B,hB⟩ := hfirst
    exact (norm_nonneg (deriv (u t) 0)).trans
      (le_ciSup ⟨B,fun y ⟨x,hx⟩ ↦ hx ▸ (le_add_of_nonneg_right (norm_nonneg _)).trans (hB x 0)⟩ 0)
  have hy : 0 ≤ temporalSup u t := by
    obtain ⟨B,hB⟩ := hfirst
    exact (norm_nonneg (derivWithin (fun s ↦ u s 0) (Ici 0) t)).trans
      (le_ciSup ⟨B,fun y ⟨x,hx⟩ ↦ hx ▸ (le_add_of_nonneg_left (norm_nonneg _)).trans (hB 0 x)⟩ 0)
  have hcont : Continuous (u t) := continuousOn_univ.mp (hu.1.continuousOn.comp
    (show ContinuousOn (fun x : ℝ ↦ (t,x)) univ by fun_prop) (fun _ _ ↦ ⟨ht,trivial⟩))
  have hEQ := energy_comparison_of_bounds hc (fun i j ↦ (hcoef.2.2.1 i j).continuousOn.mono hKG)
    hcmp hu.2.2.2.1 ht hcont hrange
  have hc₁ : C₁ ≤ C := le_add_of_nonneg_right hC₂
  have hc₂ : C₂ ≤ C := le_add_of_nonneg_left hC₁
  have hcoeff' := hcoeff P hu t hmem ht hrange hfirst
  have hforce' := hforcing P hu t hmem ht hrange hfirst
  refine ⟨_, hder.mono_of_mem_nhdsWithin hne,energy_from_tame_estimates P hu hc hC ht hx hy
    hEQ.1 ⟨hcoeff'.1.trans hc₁,hcoeff'.2.trans (mul_le_mul_of_nonneg_right hc₁ (add_nonneg hx hy)),?_⟩⟩
  intro j hj
  exact (hforce' j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ hx)
    (Real.sqrt_nonneg _))

theorem theorem69_from_standard_results (hLocal : CitedSobolevLocalTheory)
    (hUniform : CitedUniformSobolevEmbedding) (hEnergy : CitedSobolevEnergyTools) :
    QuotedTheorem69 := by
  intro m G A S hG hA hS hsym K hK hKG
  have hcoef : SymmetricCoefficients G A S := ⟨hG,hA,hS,hsym⟩
  have hScont (i j : Fin m) : ContinuousOn (fun U ↦ S U i j) K :=
    (hS i j).continuousOn.mono hKG
  obtain ⟨a,b,ha,hab,hbound⟩ := compact_quadratic_bounds hK hScont
    (fun U hU ↦ (hsym U (hKG hU)).1)
  refine ⟨a,b,ha,hab,?_⟩
  intro k hk
  obtain ⟨C,hC,hEE⟩ := energy_inequality_from_tools hEnergy hUniform hcoef hk hK hKG ha hbound
  refine ⟨C,hC,?_⟩
  intro φ J₀ hcomp hφ hJ₀ hInterior
  have hinit : SobolevInitial G k φ J₀ := ⟨hφ,fun x ↦ hKG (interior_subset (hInterior x)),hJ₀⟩
  obtain ⟨Q⟩ := hLocal.maximal_solution m G A S hcoef k hk φ J₀ hinit K hK hKG hInterior
  obtain ⟨T₁,hpos,hT₁,hRange⟩ := short_time_in_compact hUniform hk Q hφ hcomp hInterior
  have hsub : Icc 0 T₁ ⊆ lifetime Q.Tstar :=
    fun t ht ↦ ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt hT₁⟩
  have hloc := restrict_sobolev_solution Q.solution hsub
  refine ⟨T₁,⟨{
    u := Q.u
    J := Q.J
    Tstar := Q.Tstar
    local_pos := hpos
    in_lifetime := hT₁
    local_solution := hloc
    local_range := hRange
    local_unique := ?_
    maximal_solution := Q.solution
    maximal := Q.maximal
    continuation := fun T hT ↦ continuation_by_restart hLocal hcoef hk Q hT
    energy_inequality := ?_
    energy_comparison := ?_
  }⟩⟩
  · intro v N hV
    exact (hLocal.unique_on_overlap m G A S hcoef k hk φ v Q.u N Q.J (Icc 0 T₁)
      inferInstance ⟨le_rfl,hpos.le⟩ (fun _ ht ↦ ht.1)
      ⟨K,hK,hKG,fun x ↦ interior_subset (hInterior x)⟩ hV hloc).1
  · intro I _ hi hK' hU t ht
    obtain ⟨B,hB⟩ := hU
    exact hEE φ Q.u Q.J Q.Tstar Q.solution t (hi ht) (hK' t ht) ⟨B,hB t ht⟩
  · intro t ht hrange
    have hcont : Continuous (Q.u t) := continuousOn_univ.mp
      (Q.solution.1.continuousOn.comp
        (show ContinuousOn (fun x : ℝ ↦ (t,x)) univ by fun_prop)
        (fun _ _ ↦ ⟨ht,trivial⟩))
    exact energy_comparison_of_bounds ha hScont hbound Q.solution.2.2.2.1 ht hcont hrange

end MajdaGradientBlowup.Proofs.PaperRoute
