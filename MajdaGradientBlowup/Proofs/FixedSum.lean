import MajdaGradientBlowup.Proofs.Statement
import MajdaGradientBlowup.PaperCompact

/-! §§6–7. The separated-support argument from MajdaGradientBlowup/PaperCompact is retained here
with the actual output sum exposed to all conclusions, including the pointwise blowup set. -/
noncomputable section
open MajdaGradientBlowup Set Filter
open scoped Topology ContDiff BigOperators

namespace MajdaGradientBlowup.Proofs.FixedSum
structure Packet (k : ℕ) where
  time : ℝ
  u : Field 3
  time_gt : scale k < time
  classicalSolution : Classical univ flux (fun _ ↦ 0) (packetDatum (freqParam k)) u time
  estimates : ∀ s ∈ Icc 0 (scale k),
    (32 / (1-s) - 1) / 6 ≤ ‖deriv (u s) 0‖ ∧
    ∀ y, ‖u s y‖ ≤ 2 ∧ ‖deriv (u s) y‖ ≤ 768 / (1-s) ∧ (3+s < |y| → u s y = 0)
  range_exact : ∀ s ∈ Icc 0 (scale k), ∀ y,
    u s y ∈ FinalConstruction.paperCompact (3/40)

private theorem packets_exist (h : FinalConstruction.ExactSinglePackets) (k : ℕ) : Nonempty (Packet k) := by
  obtain ⟨τ, u, hτ, hsol, he, hK⟩ := h (scale k) ⟨Datum.actual_scale_pos k, Datum.actual_scale_lt_one k⟩
    (freqParam k) (Scales.actual_frequency k).1 (Scales.actual_frequency k).2.le
  exact ⟨⟨τ, u, hτ, hsol, he, hK⟩⟩

private def scaled (P : ∀ k, Packet k) (k : ℕ) (t x : ℝ) : V :=
  (P k).u (scale k * t) (scale k * (x - MajdaGradientBlowup.center k))

def glued (P : ∀ k, Packet k) (t x : ℝ) : V := ∑' k, scaled P k t x

private theorem internal_time (k : ℕ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    scale k * t ∈ Icc 0 (scale k) := by
  simpa only [Scales.scale_succ_eq] using
    Scales.internal_time_mem (show 1 ≤ k + 1 by omega) (show t ∈ Icc 0 1 from ⟨ht.1, ht.2.le⟩)

private theorem scaled_zero (P : ∀ k, Packet k) (k : ℕ) {t x : ℝ} (ht : t ∈ Ico 0 1)
    (hx : x ∉ Scales.packetBand (k + 1)) : scaled P k t x = 0 := by
  apply (((P k).estimates _ (internal_time k ht)).2 _).2.2
  by_contra! bad
  apply hx
  apply Scales.scaled_support_radius (by omega) ht.2.le
  simpa only [Scales.scale_succ_eq, Nat.cast_add, Nat.cast_one, MajdaGradientBlowup.center] using bad

private theorem isolated_at (x : ℝ) : ∃ k, ∀ j, j ≠ k → x ∉ Scales.packetBand (j + 1) := by
  by_cases h : ∃ k, x ∈ Scales.packetBand (k + 1)
  · obtain ⟨k, hx⟩ := h
    exact ⟨k, fun j hj hy ↦ (disjoint_left.1 (Scales.packetBand_disjoint (by omega :
      k + 1 ≠ j + 1))) hx hy⟩
  · exact ⟨0, fun j _ hj ↦ h ⟨j, hj⟩⟩

private theorem local_equality (P : ∀ k, Packet k) {k : ℕ} {x : ℝ}
    (hx : ∀ j, j ≠ k → x ∉ Scales.packetBand (j + 1)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Ico 0 1, glued P t y = scaled P k t y := by
  have hlf : LocallyFinite (fun j ↦ Scales.packetBand (j + 1)) := by
    simpa only [Scales.packetBand_succ_eq] using Scales.actual_bands_locallyFinite
  filter_upwards [hlf.eventually_subset (fun _ ↦ isClosed_Icc) x] with y hy t ht
  apply tsum_eq_single k
  exact fun j hj ↦ scaled_zero P j ht (fun hyj ↦ hx j hj (hy hyj))

private theorem scaled_smooth (P : ∀ k, Packet k) (k : ℕ) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ scaled P k z.1 z.2) (Window 1) := by
  let Φ := fun z : ℝ × ℝ ↦ (scale k * z.1, scale k * (z.2 - MajdaGradientBlowup.center k))
  have hφ : ContDiff ℝ 1 Φ := by dsimp [Φ]; fun_prop
  apply (P k).classicalSolution.1.comp hφ.contDiffOn
  intro z hz
  have ht := internal_time k hz.1
  exact ⟨⟨ht.1, ht.2.trans_lt (P k).time_gt⟩, trivial⟩

private theorem glued_smooth (P : ∀ k, Packet k) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ glued P z.1 z.2) (Window 1) := by
  intro z hz
  obtain ⟨k, hk⟩ := isolated_at z.2
  apply (scaled_smooth P k z hz).congr_of_eventuallyEq_of_mem _ hz
  have hy := (continuous_snd.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[Window 1] z ≤ 𝓝 z)).eventually (local_equality P hk)
  filter_upwards [hy, self_mem_nhdsWithin] with w hw hwin
  exact hw w.1 hwin.1

private theorem glued_initial (P : ∀ k, Packet k) (x : ℝ) : glued P 0 x = datum x := by
  unfold glued datum
  apply tsum_congr
  intro k
  simpa only [scaled, mul_zero] using (P k).classicalSolution.2.1 (scale k * (x - MajdaGradientBlowup.center k))

/-- Spatial differentiation of an affine rescaling; it also applies to the flux profile. -/
private theorem deriv_affine (f : ℝ → V) (s c x : ℝ) :
    deriv (fun y ↦ f (s * (y - c))) x = s • deriv f (s * (x - c)) := by
  calc
    _ = deriv (fun y ↦ f (s*y)) (x-c) := deriv_comp_sub_const _ _ _
    _ = _ := deriv_comp_mul_left _ _ _

private theorem scaled_pde (P : ∀ k, Packet k) (k : ℕ) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ scaled P k s x)
      (0 - deriv (fun y ↦ flux (scaled P k t y)) x) (Ici 0) t := by
  have htime := internal_time k ht
  let z := scale k * (x - MajdaGradientBlowup.center k)
  have h := ((P k).classicalSolution.2.2.1 (scale k * t)
    ⟨htime.1, htime.2.trans_lt (P k).time_gt⟩ z).2
  have hscale : HasDerivAt (fun s : ℝ ↦ scale k * s) (scale k) t := by
    simpa using (hasDerivAt_id t).const_mul (scale k)
  have hmap : MapsTo (fun s : ℝ ↦ scale k * s) (Ici 0) (Ici 0) :=
    fun _ hs ↦ mul_nonneg (Datum.actual_scale_pos k).le hs
  have hc := h.scomp t hscale.hasDerivWithinAt hmap
  change HasDerivWithinAt (fun s ↦ (P k).u (scale k*s) z)
    (0 - deriv (fun y ↦ (fun w ↦ flux ((P k).u (scale k*t) w)) (scale k * (y - MajdaGradientBlowup.center k))) x)
    (Ici 0) t
  rw [deriv_affine (fun w ↦ flux ((P k).u (scale k*t) w)) (scale k) (MajdaGradientBlowup.center k) x]
  simpa only [Function.comp_def, z, zero_sub, smul_neg] using hc

private theorem glued_pde (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ glued P s x) (0 - deriv (fun y ↦ flux (glued P t y)) x)
      (Ici 0) t := by
  obtain ⟨k, hk⟩ := isolated_at x
  have hl := local_equality P hk
  have hspace : (fun y ↦ flux (glued P t y)) =ᶠ[𝓝 x] (fun y ↦ flux (scaled P k t y)) :=
    hl.mono (fun y hy ↦ congrArg flux (hy t ht))
  rw [hspace.deriv_eq]
  apply (scaled_pde P k ht x).congr_of_eventuallyEq_of_mem _ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with s hs hlt
  exact hl.self_of_nhds s ⟨hs, hlt⟩

private theorem state_bound (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    ‖glued P t x‖ ≤ 2 := by
  obtain ⟨k, hk⟩ := isolated_at x
  rw [(local_equality P hk).self_of_nhds t ht]
  exact (((P k).estimates _ (internal_time k ht)).2 _).1

private theorem exact_range (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1)
    (x : ℝ) : glued P t x ∈ FinalConstruction.paperCompact (3/40) := by
  obtain ⟨k, hk⟩ := isolated_at x
  rw [(local_equality P hk).self_of_nhds t ht]
  exact (P k).range_exact _ (internal_time k ht) _

private theorem gradient_bound (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    ‖deriv (glued P t) x‖ ≤ 768 / (1 - t) := by
  obtain ⟨k, hk⟩ := isolated_at x
  have heq : glued P t =ᶠ[𝓝 x] scaled P k t := (local_equality P hk).mono (fun y hy ↦ hy t ht)
  rw [heq.deriv_eq]
  unfold scaled
  rw [deriv_affine, norm_smul, Real.norm_eq_abs, abs_of_pos (Datum.actual_scale_pos _)]
  have h := (((P k).estimates _ (internal_time k ht)).2 (scale k * (x - MajdaGradientBlowup.center k))).2.1
  have hs := Scales.scaled_upper (k + 1) ht.1 ht.2
  rw [Scales.scale_succ_eq] at hs
  calc
    _ ≤ scale k * (768 / (1 - scale k * t)) := mul_le_mul_of_nonneg_left h (Datum.actual_scale_pos _).le
    _ = 768 * (scale k / (1 - scale k * t)) := by ring
    _ ≤ 768 * (1 / (1 - t)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

private theorem lower_at_center (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (k : ℕ) :
    Scales.centerLower (k + 1) t ≤ ‖deriv (glued P t) (MajdaGradientBlowup.center k)‖ := by
  have hx : MajdaGradientBlowup.center k ∈ Scales.packetBand (k + 1) := by
    rw [Scales.packetBand_succ_eq]
    exact ⟨by linarith, by linarith⟩
  have heq := local_equality P (k := k) (x := MajdaGradientBlowup.center k)
    (fun j hj hy ↦ (disjoint_left.1 (Scales.packetBand_disjoint (by omega :
      k + 1 ≠ j + 1))) hx hy)
  have hg : glued P t =ᶠ[𝓝 (MajdaGradientBlowup.center k)] scaled P k t := heq.mono (fun y hy ↦ hy t ht)
  rw [hg.deriv_eq]
  unfold scaled Scales.centerLower
  rw [deriv_affine, norm_smul, Real.norm_eq_abs, abs_of_pos (Datum.actual_scale_pos _),
    Scales.scale_succ_eq, sub_self, mul_zero]
  exact mul_le_mul_of_nonneg_left ((P k).estimates _ (internal_time k ht)).1 (Datum.actual_scale_pos _).le


/-- Select the packet exactly once at each of the stated scales. -/
noncomputable def choosePackets (h : FinalConstruction.ExactSinglePackets) (k : ℕ) : Packet k :=
  Classical.choice (packets_exist h k)

theorem glued_classical (P : ∀ k, Packet k) :
    MajdaGradientBlowup.Proofs.C1SolutionOn univ flux datum (glued P) (Ico 0 1) := by
  refine ⟨glued_smooth P,glued_initial P,fun t ht x ↦ ⟨trivial,?_⟩⟩
  simpa only [zero_sub] using (glued_pde P ht x).mono (show Ico (0:ℝ) 1 ⊆ Ici 0 from fun t h ↦ h.1)

theorem pointwise_bound (P : ∀ k, Packet k) (x : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Ico (0:ℝ) 1, ‖deriv (glued P t) x‖ ≤ B := by
  obtain ⟨k,hk⟩ := isolated_at x
  refine ⟨scale k*(768/(1-scale k)),?_⟩
  intro t ht
  have heq : glued P t =ᶠ[𝓝 x] scaled P k t :=
    (local_equality P hk).mono fun y hy ↦ hy t ht
  rw [heq.deriv_eq]
  unfold scaled
  rw [deriv_affine,norm_smul,Real.norm_eq_abs,abs_of_pos (Datum.actual_scale_pos k)]
  apply mul_le_mul_of_nonneg_left _ (Datum.actual_scale_pos k).le
  have h := (((P k).estimates _ (internal_time k ht)).2 (scale k*(x-MajdaGradientBlowup.center k))).2.1
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr (Datum.actual_scale_lt_one k))
    (sub_le_sub_left (mul_le_of_le_one_right (Datum.actual_scale_pos k).le ht.2.le) 1))

theorem assembled (P : ∀ k, Packet k) :
    MajdaGradientBlowup.Proofs.C1SolutionOn univ flux datum (glued P) (Ico 0 1) ∧ MajdaGradientBlowup.Proofs.ProperStripBounds (glued P) 1 ∧
    (∀ t ∈ Ico 0 1, ∀ x, glued P t x ∈ PaperFrozen.Khalf) ∧
    (∀ t ∈ Ico 0 1, ∀ x, ‖deriv (glued P t) x‖ ≤ 768/(1-t)) ∧
    (∀ t ∈ Ico 0 1, ∀ B : ℝ, B < (32/(1-t)-1)/6 → ∃ x, B < ‖deriv (glued P t) x‖) ∧
    (∀ x, ∃ B : ℝ, ∀ t ∈ Ico 0 1, ‖deriv (glued P t) x‖ ≤ B) := by
  refine ⟨glued_classical P,?_,fun _ ht x ↦ exact_range P ht x,
    fun _ ht x ↦ gradient_bound P ht x,?_,pointwise_bound P⟩
  · intro T hT
    refine ⟨2+768/(1-T),?_⟩
    intro t ht x
    have htm : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hT.2⟩
    exact add_le_add (state_bound P htm x) ((gradient_bound P htm x).trans
      (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hT.2) (sub_le_sub_left ht.2 1)))
  · intro t ht B hB
    exact Scales.threshold_at_actual_centers ht.2 hB (lower_at_center P ht)

/-- Same actual solution, with divergence in the supremum and pointwise boundedness. -/
theorem pointwise_and_global (single : FinalConstruction.ExactSinglePackets) :
    ∃ u : MajdaGradientBlowup.Field 3, MajdaGradientBlowup.Proofs.C1SolutionOn univ flux datum u (Ico 0 1) ∧
      (∀ x, ∃ B : ℝ, ∀ t ∈ Ico 0 1, ‖deriv (u t) x‖ ≤ B) ∧
      Tendsto (fun t ↦ ⨆ x : ℝ, ‖deriv (u t) x‖) (𝓝[<] (1:ℝ)) atTop := by
  let P := choosePackets single
  obtain ⟨hc,_,_,hi,lo,hp⟩ := assembled P
  exact ⟨glued P,hc,hp,gradient_norm_limit hi lo⟩

end MajdaGradientBlowup.Proofs.FixedSum
