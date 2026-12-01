import MajdaLi.FinalConstruction
import MajdaLi.EnvelopeFinish
import MajdaLi.Packets
import MajdaLi.Datum
import MajdaLi.TracedCones
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Assembly with the exact compact range from the frozen paper. This repeats the proven
separated-support argument with an additional range field on each chosen packet. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators

/-- The passage to t ↑ 1 from the exact full-space lower bound (Proposition 7.5). -/
theorem MajdaLi.gradient_norm_limit {u : MajdaLi.Field 3}
    (hu : ∀ t ∈ Ico 0 1, ∀ x, ‖deriv (u t) x‖ ≤ 768/(1-t))
    (hl : ∀ t ∈ Ico 0 1, ∀ B : ℝ, B < (32/(1-t)-1)/6 → ∃ x, B < ‖deriv (u t) x‖) :
    Tendsto (fun t ↦ ⨆ x : ℝ, ‖deriv (u t) x‖) (𝓝[<] (1 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  let A := |B|+2
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg B]
  have hs : 1-1/A < 1 := by linarith [one_div_pos.mpr hA]
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  have hpos : 0 ≤ t := by
    have hinv : 1/A ≤ 1 := (div_le_one hA).2 hA1
    linarith [ht.1]
  have htt : t ∈ Ico 0 1 := ⟨hpos,ht.2⟩
  have hsmall : 1-t < 1/A := by linarith [ht.1]
  have hgt : A < 1/(1-t) := by
    apply (lt_div_iff₀ (sub_pos.mpr ht.2)).2
    simpa only [mul_comm] using (lt_div_iff₀ hA).1 hsmall
  have hB : B < (32/(1-t)-1)/6 := by
    have h := mul_lt_mul_of_pos_left hgt (by norm_num : (0:ℝ)<32)
    dsimp [A] at h
    rw [mul_one_div] at h
    linarith [le_abs_self B,abs_nonneg B]
  obtain ⟨x,hx⟩ := hl t htt B hB
  apply hx.le.trans
  apply le_ciSup _ x
  exact ⟨768/(1-t), by rintro _ ⟨y,rfl⟩; exact hu t htt y⟩

namespace MajdaLi.PaperCompact

/-- The single-packet theorem evaluated at the scales and frequencies from the fixed datum. -/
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
  (P k).u (scale k * t) (scale k * (x - center k))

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
  simpa only [Scales.scale_succ_eq, Nat.cast_add, Nat.cast_one, center] using bad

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
  let Φ := fun z : ℝ × ℝ ↦ (scale k * z.1, scale k * (z.2 - center k))
  have hφ : ContDiff ℝ 1 Φ := by dsimp [Φ]; fun_prop
  apply (P k).classicalSolution.1.comp hφ.contDiffOn
  intro z hz
  have ht := internal_time k hz.1
  exact ⟨⟨ht.1, ht.2.trans_lt (P k).time_gt⟩, trivial⟩

private theorem glued_cover (P : ∀ k, Packet k) (z : ℝ × ℝ) (hz : z ∈ Window 1) :
    (∃ k, (fun y : ℝ × ℝ ↦ glued P y.1 y.2) =ᶠ[𝓝[Window 1] z]
      (fun y : ℝ × ℝ ↦ scaled P k y.1 y.2)) ∨
    ((fun y : ℝ × ℝ ↦ glued P y.1 y.2) =ᶠ[𝓝[Window 1] z] (fun _ ↦ (0:V))) := by
  let w : ℕ → (ℝ × ℝ) → V := fun k y ↦ scaled P k y.1 y.2
  have hzero (k : ℕ) (y : TracedCones.Strip) (hy : y ∉ TracedCones.cone k) :
      w k y.val = 0 := by
    apply (((P k).estimates _ (internal_time k y.property.1)).2 _).2.2
    exact lt_of_not_ge (fun h ↦ hy (TracedCones.cone_mem_of_scaled h))
  exact TracedCones.relative_sum_cases w hzero z hz

private theorem glued_smooth (P : ∀ k, Packet k) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ glued P z.1 z.2) (Window 1) := by
  intro z hz
  rcases glued_cover P z hz with ⟨k,hk⟩ | hzero
  · exact (scaled_smooth P k z hz).congr_of_eventuallyEq_of_mem hk hz
  · exact (contDiffOn_const (c := (0:V)) z hz).congr_of_eventuallyEq_of_mem hzero hz

private theorem glued_initial (P : ∀ k, Packet k) (x : ℝ) : glued P 0 x = datum x := by
  unfold glued datum
  apply tsum_congr
  intro k
  simpa only [scaled, mul_zero] using (P k).classicalSolution.2.1 (scale k * (x - center k))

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
  let z := scale k * (x - center k)
  have h := ((P k).classicalSolution.2.2.1 (scale k * t)
    ⟨htime.1, htime.2.trans_lt (P k).time_gt⟩ z).2
  have hscale : HasDerivAt (fun s : ℝ ↦ scale k * s) (scale k) t := by
    simpa using (hasDerivAt_id t).const_mul (scale k)
  have hmap : MapsTo (fun s : ℝ ↦ scale k * s) (Ici 0) (Ici 0) :=
    fun _ hs ↦ mul_nonneg (Datum.actual_scale_pos k).le hs
  have hc := h.scomp t hscale.hasDerivWithinAt hmap
  change HasDerivWithinAt (fun s ↦ (P k).u (scale k*s) z)
    (0 - deriv (fun y ↦ (fun w ↦ flux ((P k).u (scale k*t) w)) (scale k * (y - center k))) x)
    (Ici 0) t
  rw [deriv_affine (fun w ↦ flux ((P k).u (scale k*t) w)) (scale k) (center k) x]
  simpa only [Function.comp_def, z, zero_sub, smul_neg] using hc

private theorem glued_pde (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ glued P s x) (0 - deriv (fun y ↦ flux (glued P t y)) x)
      (Ici 0) t := by
  have transfer (v : Field 3)
      (he : (fun y : ℝ × ℝ ↦ glued P y.1 y.2) =ᶠ[𝓝[Window 1] (t,x)]
        (fun y : ℝ × ℝ ↦ v y.1 y.2))
      (hd : HasDerivWithinAt (fun s ↦ v s x) (0 - deriv (fun y ↦ flux (v t y)) x)
        (Ici 0) t) :
      HasDerivWithinAt (fun s ↦ glued P s x) (0 - deriv (fun y ↦ flux (glued P t y)) x)
        (Ici 0) t := by
    have sx : Continuous (fun y : ℝ ↦ (t,y)) := by fun_prop
    have hx : Tendsto (fun y : ℝ ↦ (t,y)) (𝓝 x) (𝓝[Window 1] (t,x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun y : ℝ ↦ (t,y)) sx.continuousAt
        (Eventually.of_forall fun _ ↦ ⟨ht,trivial⟩)
    have hs : (fun y ↦ flux (glued P t y)) =ᶠ[𝓝 x] (fun y ↦ flux (v t y)) :=
      (hx.eventually he).mono (fun _ hy ↦ congrArg flux hy)
    rw [hs.deriv_eq]
    apply hd.congr_of_eventuallyEq_of_mem _ ht.1
    have st : Continuous (fun s : ℝ ↦ (s,x)) := by fun_prop
    have htmap : Tendsto (fun s : ℝ ↦ (s,x)) (𝓝[Ici 0] t) (𝓝[Window 1] (t,x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ (s,x))
        (st.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with r hr hlt
      exact ⟨⟨hr,hlt⟩,trivial⟩
    exact htmap.eventually he
  rcases glued_cover P (t,x) ⟨ht,trivial⟩ with ⟨k,hk⟩ | hzero
  · exact transfer (scaled P k) hk (scaled_pde P k ht x)
  · apply transfer (fun _ _ ↦ 0) hzero
    simpa only [deriv_const, sub_zero] using (hasDerivWithinAt_const t (Ici (0:ℝ)) (0:V))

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

private theorem scaled_derivative_norm (P : ∀ k, Packet k) (k : ℕ) (t x : ℝ) :
    ‖deriv (scaled P k t) x‖ =
      scale k * ‖deriv ((P k).u (scale k*t)) (scale k*(x-center k))‖ := by
  unfold scaled
  rw [deriv_affine, norm_smul, Real.norm_eq_abs, abs_of_pos (Datum.actual_scale_pos _)]

private theorem scaled_deriv_bound (P : ∀ k, Packet k) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 1) (x : ℝ) :
    ‖deriv (scaled P k t) x‖ ≤ 768 / (1 - t) := by
  rw [scaled_derivative_norm]
  have h := (((P k).estimates _ (internal_time k ht)).2 (scale k * (x - center k))).2.1
  have hs := Scales.scaled_upper (k + 1) ht.1 ht.2
  rw [Scales.scale_succ_eq] at hs
  calc
    _ ≤ scale k * (768 / (1 - scale k * t)) := mul_le_mul_of_nonneg_left h (Datum.actual_scale_pos _).le
    _ = 768 * (scale k / (1 - scale k * t)) := by ring
    _ ≤ 768 * (1 / (1 - t)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

private theorem gradient_bound (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) (x : ℝ) :
    ‖deriv (glued P t) x‖ ≤ 768 / (1 - t) := by
  obtain ⟨k, hk⟩ := isolated_at x
  have heq : glued P t =ᶠ[𝓝 x] scaled P k t := (local_equality P hk).mono (fun y hy ↦ hy t ht)
  rw [heq.deriv_eq]
  exact scaled_deriv_bound P k ht x

private def tracedInterval (k : ℕ) (t : ℝ) : Set ℝ :=
  {x | |scale k*(x-center k)| ≤ 3+scale k*t}

private theorem trace_closed (k : ℕ) (t : ℝ) : IsClosed (tracedInterval k t) := by
  have h : Continuous (fun x : ℝ ↦ |scale k*(x-center k)|) := by fun_prop
  exact isClosed_le h continuous_const

private theorem trace_subset (k : ℕ) {t : ℝ} (ht : t < 1) :
    tracedInterval k t ⊆ Scales.packetBand (k+1) := by
  intro x hx
  change |scale k*(x-center k)| ≤ 3+scale k*t at hx
  apply Scales.scaled_support_radius (by omega) ht.le
  simpa only [Scales.scale_succ_eq, Nat.cast_add, Nat.cast_one, center] using hx

private theorem derivative_zero_off_trace (P : ∀ k, Packet k) (k : ℕ)
    {t x : ℝ} (ht : t ∈ Ico 0 1) (hx : x ∉ tracedInterval k t) :
    deriv (scaled P k t) x = 0 := by
  have hzero : scaled P k t =ᶠ[𝓝 x] (fun _ ↦ (0:V)) := by
    filter_upwards [(trace_closed k t).isOpen_compl.mem_nhds hx] with y hy
    exact (((P k).estimates _ (internal_time k ht)).2 _).2.2 (lt_of_not_ge hy)
  rw [hzero.deriv_eq, deriv_const]

private theorem supremum_scaled (P : ∀ k, Packet k) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 1) :
    (⨆ x : ℝ, ‖deriv (scaled P k t) x‖) =
      scale k * (⨆ y : ℝ, ‖deriv ((P k).u (scale k*t)) y‖) := by
  have hscaled : BddAbove (range fun x : ℝ ↦ ‖deriv (scaled P k t) x‖) :=
    ⟨768/(1-t),range_subset_iff.mpr (scaled_deriv_bound P k ht)⟩
  have hinternal : BddAbove (range fun y : ℝ ↦ ‖deriv ((P k).u (scale k*t)) y‖) :=
    ⟨768/(1-scale k*t),range_subset_iff.mpr (fun y ↦
      (((P k).estimates _ (internal_time k ht)).2 y).2.1)⟩
  have hs := Datum.actual_scale_pos k
  refine le_antisymm (ciSup_le (fun x ↦ ?_)) ?_
  · rw [scaled_derivative_norm]
    exact mul_le_mul_of_nonneg_left (le_ciSup hinternal _) hs.le
  · rw [← le_div_iff₀' hs]
    apply ciSup_le
    intro y
    let x := y / scale k + center k
    have hxy : scale k*(x-center k) = y := by
      dsimp [x]
      rw [add_sub_cancel_right]
      field_simp [hs.ne']
    apply (le_div_iff₀' hs).2
    simpa only [scaled_derivative_norm, hxy] using (le_ciSup hscaled x)

/-- The two supremum equalities in the gradient identity, on the original locally
finite sum and the original affine spatial rescaling. -/
theorem exact_gradient_identity (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) :
    (⨆ x : ℝ, ‖deriv (glued P t) x‖) =
      (⨆ k : ℕ, ⨆ x : ℝ, ‖deriv (scaled P k t) x‖) ∧
    (⨆ k : ℕ, ⨆ x : ℝ, ‖deriv (scaled P k t) x‖) =
      (⨆ k : ℕ, scale k * (⨆ y : ℝ, ‖deriv ((P k).u (scale k*t)) y‖)) := by
  constructor
  · have hb₀ : BddAbove (range fun x : ℝ ↦ ‖deriv (glued P t) x‖) :=
      ⟨768/(1-t),range_subset_iff.mpr (gradient_bound P ht)⟩
    have hb₁ (k : ℕ) : BddAbove (range fun x : ℝ ↦ ‖deriv (scaled P k t) x‖) :=
      ⟨768/(1-t),range_subset_iff.mpr (scaled_deriv_bound P k ht)⟩
    have hb₂ : BddAbove (range fun k : ℕ ↦ ⨆ x : ℝ, ‖deriv (scaled P k t) x‖) :=
      ⟨768/(1-t),range_subset_iff.mpr (fun k ↦ ciSup_le (scaled_deriv_bound P k ht))⟩
    apply le_antisymm
    · apply ciSup_le
      intro x
      obtain ⟨k,hk⟩ := isolated_at x
      have e : glued P t =ᶠ[𝓝 x] scaled P k t := (local_equality P hk).mono fun _ h ↦ h t ht
      rw [e.deriv_eq]
      exact (le_ciSup (hb₁ k) x).trans (le_ciSup hb₂ k)
    · apply ciSup_le
      intro k
      apply ciSup_le
      intro x
      by_cases hx : x ∈ tracedInterval k t
      · have hi := trace_subset k ht.2 hx
        have hk : ∀ j, j ≠ k → x ∉ Scales.packetBand (j+1) := by
          intro j hj hjx
          exact disjoint_left.1 (Scales.packetBand_disjoint (by omega :
            k+1 ≠ j+1)) hi hjx
        have e : glued P t =ᶠ[𝓝 x] scaled P k t := (local_equality P hk).mono fun _ h ↦ h t ht
        rw [← e.deriv_eq]
        exact le_ciSup hb₀ x
      · rw [derivative_zero_off_trace P k ht hx, norm_zero]
        exact (norm_nonneg _).trans (le_ciSup hb₀ x)
  · simp only [supremum_scaled P _ ht]

/-- The lower bound obtained by taking the supremum of the increasing sequence gₙ(t). -/
theorem lower_bound_from_gradient_identity (P : ∀ k, Packet k) {t : ℝ} (ht : t ∈ Ico 0 1) :
    (32/(1-t)-1)/6 ≤ ⨆ x : ℝ, ‖deriv (glued P t) x‖ := by
  have hs := (Scales.centerLower_monotone_and_sup ht.1 ht.2).2.2
  have ⟨h₀,h₁⟩ := exact_gradient_identity P ht
  rw [← hs, h₀, h₁]
  have hb : BddAbove
      (range fun k : ℕ ↦ scale k * (⨆ y : ℝ, ‖deriv ((P k).u (scale k*t)) y‖)) := by
    refine ⟨768/(1-t), range_subset_iff.mpr fun k ↦ ?_⟩
    rw [← supremum_scaled P k ht]
    exact ciSup_le (scaled_deriv_bound P k ht)
  apply ciSup_le
  intro k
  unfold Scales.centerLower
  rw [Scales.scale_succ_eq]
  refine (mul_le_mul_of_nonneg_left ?_ (Datum.actual_scale_pos k).le).trans
    (le_ciSup hb k)
  have hu : BddAbove (range fun y : ℝ ↦ ‖deriv ((P k).u (scale k*t)) y‖) :=
    ⟨768/(1-scale k*t), range_subset_iff.mpr fun y ↦
      (((P k).estimates _ (internal_time k ht)).2 y).2.1⟩
  exact ((P k).estimates _ (internal_time k ht)).1.trans (le_ciSup hu (0:ℝ))

private theorem witness_below_lower_bound (P : ∀ k, Packet k) {t : ℝ}
    (ht : t ∈ Ico 0 1) {B : ℝ} (hB : B < (32/(1-t)-1)/6) :
    ∃ x : ℝ, B < ‖deriv (glued P t) x‖ := by
  by_contra! hh
  exact hB.not_ge ((lower_bound_from_gradient_identity P ht).trans (ciSup_le hh))

/-- The weaker existential compact conclusion also follows from the exact packet estimates. -/
theorem solution_of_singlePackets (h : FinalConstruction.ExactSinglePackets) :
    ∃ u : Field 3, Classical univ flux (fun _ ↦ 0) datum u 1 ∧
      (∃ K : Set V, IsCompact K ∧ ∀ t ∈ Ico 0 1, ∀ x, u t x ∈ K) ∧
      StripBound u 1 1 ∧
      (∀ t ∈ Ico 0 1, ∀ x, ‖deriv (u t) x‖ ≤ 768/(1-t)) ∧
      (∀ t ∈ Ico 0 1, ∀ B : ℝ, B < (32/(1-t)-1)/6 → ∃ x, B < ‖deriv (u t) x‖) := by
  let P := fun k ↦ Classical.choice (packets_exist h k)
  refine ⟨glued P, ⟨glued_smooth P, glued_initial P, fun t ht x ↦ ⟨trivial, glued_pde P ht x⟩, ?_⟩,
    ⟨Metric.closedBall 0 2, isCompact_closedBall _ _, ?_⟩, ?_, fun t ht x ↦ gradient_bound P ht x, ?_⟩
  · intro T hT
    refine ⟨2 + 768/(1-T), fun t ht x ↦ ?_⟩
    have ht' : t ∈ Ico 0 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
    apply add_le_add (state_bound P ht' x)
    exact (gradient_bound P ht' x).trans
      (div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 hT.2) (by linarith [ht.2]))
  · intro t ht x
    simpa [Metric.mem_closedBall, dist_zero_right] using state_bound P ht x
  · refine ⟨2, by norm_num, fun T hT t ht x ↦ state_bound P ⟨ht.1, ?_⟩ x⟩
    exact ht.2.trans_lt (by simpa using hT.2)
  · intro t ht B hB
    exact witness_below_lower_bound P ht hB

/-- The original sum for a specified family of local solutions. -/
theorem glued_in_exact_compact (P : ∀ k, Packet k) :
    let u := glued P
    Classical univ flux (fun _ ↦ 0) datum u 1 ∧
      (∀ t ∈ Ico 0 1, ∀ x, ‖u t x‖ ≤ 2) ∧
      (∀ t ∈ Ico 0 1, ∀ x, u t x ∈ FinalConstruction.paperCompact (3/40)) ∧
      (∀ t ∈ Ico 0 1, ∀ x, ‖deriv (u t) x‖ ≤ 768 / (1 - t)) ∧
      (∀ t ∈ Ico 0 1, ∀ B : ℝ,
        B < (32 / (1 - t) - 1) / 6 → ∃ x, B < ‖deriv (u t) x‖) := by
  refine ⟨⟨glued_smooth P, glued_initial P,
    fun t ht x ↦ ⟨trivial, glued_pde P ht x⟩, ?_⟩,
    fun t ht x ↦ state_bound P ht x, fun t ht x ↦ exact_range P ht x,
    fun t ht x ↦ gradient_bound P ht x, ?_⟩
  · intro T hT
    refine ⟨2 + 768 / (1 - T), fun t ht x ↦ ?_⟩
    have ht' : t ∈ Ico 0 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
    apply add_le_add (state_bound P ht' x)
    exact (gradient_bound P ht' x).trans
      (div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 hT.2) (by linarith [ht.2]))
  · intro t ht B hB
    exact witness_below_lower_bound P ht hB

/-- The same assembly preserves both the physical bound and the paper's exact half compact. -/
theorem solution_in_exact_compact (h : FinalConstruction.ExactSinglePackets) :
    ∃ u : Field 3, Classical univ flux (fun _ ↦ 0) datum u 1 ∧
      (∀ t ∈ Ico 0 1, ∀ x, ‖u t x‖ ≤ 2) ∧
      (∀ t ∈ Ico 0 1, ∀ x, u t x ∈ FinalConstruction.paperCompact (3/40)) ∧
      (∀ t ∈ Ico 0 1, ∀ x, ‖deriv (u t) x‖ ≤ 768 / (1 - t)) ∧
      (∀ t ∈ Ico 0 1, ∀ B : ℝ,
        B < (32 / (1 - t) - 1) / 6 → ∃ x, B < ‖deriv (u t) x‖) := by
  let P := fun k ↦ Classical.choice (packets_exist h k)
  exact ⟨glued P, glued_in_exact_compact P⟩


/-- Compactness of the actual chart image of the norm cube, at any fixed radius. -/
theorem paperCompact_isCompact (radius : ℝ) :
    IsCompact (FinalConstruction.paperCompact radius) := by
  have hb : Continuous (fun v : V ↦ Bounds.base.mulVec v) := by
    apply continuous_pi
    intro i
    change Continuous (fun v : V ↦ ∑ j, Bounds.base i j * v j)
    fun_prop
  exact ((isCompact_closedBall (0 : V) radius).image hb).image
    Geometry.chart_analytic.continuous

/-- The smaller chart cube is contained in the larger one. -/
theorem paperCompact_mono {r s : ℝ} (hrs : r ≤ s) :
    FinalConstruction.paperCompact r ⊆ FinalConstruction.paperCompact s := by
  intro U hU
  obtain ⟨Y, ⟨v, hv, rfl⟩, rfl⟩ := hU
  refine ⟨Bounds.base.mulVec v, ⟨v, ?_, rfl⟩, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  exact hv.trans hrs

end MajdaLi.PaperCompact
