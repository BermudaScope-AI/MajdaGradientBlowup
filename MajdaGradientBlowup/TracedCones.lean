import MajdaGradientBlowup.Datum
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The cone sets and the relative open cover in v10's gluing lemma
(TeX lines 3627–3728). The neighbourhoods are defined using Euclidean
spacetime distance, as stated in the manuscript. -/

noncomputable section
open MajdaGradientBlowup Set Filter
open scoped Topology

namespace MajdaGradientBlowup.TracedCones

abbrev Strip := ↥(Window 1)

def cone (k : ℕ) : Set Strip :=
  {z | |z.val.2-center k| ≤ 3/scale k + z.val.1}

def euclideanDistance (z w : Strip) : ℝ :=
  Real.sqrt ((z.val.1-w.val.1)^2 + (z.val.2-w.val.2)^2)

def neighbourhood (k : ℕ) : Set Strip :=
  {z | sInf ((euclideanDistance z) '' cone k) < 3}

theorem cone_closed (k : ℕ) : IsClosed (cone k) := by
  have ht : Continuous (fun z : Strip ↦ z.val.1) := continuous_subtype_val.fst
  have hx : Continuous (fun z : Strip ↦ z.val.2) := continuous_subtype_val.snd
  exact isClosed_le ((hx.sub continuous_const).abs) (continuous_const.add ht)

theorem scaled_coordinates_le {k : ℕ} {z : Strip} (h : z ∈ cone k) :
    |scale k*(z.val.2-center k)| ≤ 3+scale k*z.val.1 := by
  have sp := Datum.actual_scale_pos k
  rw [abs_mul, abs_of_pos sp]
  have h₁ := mul_le_mul_of_nonneg_left h sp.le
  have eq : scale k * (3/scale k+z.val.1) = 3+scale k*z.val.1 := by
    field_simp [sp.ne']
  exact h₁.trans_eq eq

theorem cone_mem_of_scaled {k : ℕ} {z : Strip}
    (h : |scale k*(z.val.2-center k)| ≤ 3+scale k*z.val.1) : z ∈ cone k := by
  have sp := Datum.actual_scale_pos k
  rw [abs_mul,abs_of_pos sp] at h
  have eq : scale k * (3/scale k+z.val.1) = 3+scale k*z.val.1 := by
    field_simp [sp.ne']
  rw [← eq] at h
  exact le_of_mul_le_mul_left h sp

private theorem spatial_band {k : ℕ} {z : Strip} (h : z ∈ cone k) :
    z.val.2 ∈ Scales.packetBand (k+1) := by
  apply Scales.scaled_support_radius (by omega) z.property.1.2.le
  simpa only [Scales.scale_succ_eq,center,Nat.cast_add,Nat.cast_one]
    using scaled_coordinates_le h

theorem union_closed : IsClosed (⋃ k, cone k) := by
  have hl : LocallyFinite (fun k ↦ Scales.packetBand (k+1)) := by
    simpa only [Scales.packetBand_succ_eq] using Scales.actual_bands_locallyFinite
  have hp := hl.preimage_continuous (continuous_subtype_val.snd :
    Continuous (fun z : Strip ↦ z.val.2))
  have hc : LocallyFinite cone := hp.subset (fun k z hz ↦ spatial_band hz)
  exact hc.isClosed_iUnion cone_closed

theorem centre_in_cone (k : ℕ) :
    (⟨(0,center k), ⟨⟨le_rfl,zero_lt_one⟩,trivial⟩⟩ : Strip) ∈ cone k := by
  change |center k-center k| ≤ 3/scale k+0
  rw [sub_self,abs_zero,add_zero]
  exact div_nonneg (by norm_num) (Datum.actual_scale_pos k).le

private theorem distance_bddBelow (z : Strip) (k : ℕ) :
    BddBelow ((euclideanDistance z) '' cone k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact Real.sqrt_nonneg _

theorem neighbourhood_open (k : ℕ) : IsOpen (neighbourhood k) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hn : (cone k).Nonempty := ⟨_,centre_in_cone k⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hzw⟩ :=
    exists_lt_of_csInf_lt (hn.image (euclideanDistance z)) hz
  have ht : Continuous (fun z : Strip ↦ z.val.1) := continuous_subtype_val.fst
  have hx : Continuous (fun z : Strip ↦ z.val.2) := continuous_subtype_val.snd
  have hd : Continuous (fun y ↦ euclideanDistance y w) := by
    unfold euclideanDistance
    exact (((ht.sub continuous_const).pow 2).add
      ((hx.sub continuous_const).pow 2)).sqrt
  apply mem_of_superset ((isOpen_lt hd continuous_const).mem_nhds hzw)
  intro y hy
  exact (csInf_le (distance_bddBelow y k) (mem_image_of_mem _ hw)).trans_lt hy

theorem cone_subset_neighbourhood (k : ℕ) : cone k ⊆ neighbourhood k := by
  intro z hz
  have h := csInf_le (distance_bddBelow z k) (mem_image_of_mem (euclideanDistance z) hz)
  exact h.trans_lt (by norm_num [euclideanDistance])

theorem cones_separated {j k : ℕ} (hjk : j ≠ k) {z w : Strip}
    (hz : z ∈ cone j) (hw : w ∈ cone k) : 6 ≤ euclideanDistance z w := by
  have hz' := spatial_band hz
  have hw' := spatial_band hw
  rw [Scales.packetBand_succ_eq] at hz' hw'
  suffices hx : 6 ≤ |z.val.2-w.val.2| by
    apply hx.trans
    change |z.val.2-w.val.2| ≤ Real.sqrt ((z.val.1-w.val.1)^2+(z.val.2-w.val.2)^2)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rcases lt_or_gt_of_ne hjk with hk | hk
  · have ho : (j:ℝ)+1 ≤ k := by exact_mod_cast hk
    have hdiff : 6 ≤ w.val.2-z.val.2 := by
      unfold center at hz' hw'
      linarith only [hz'.2,hw'.1,ho]
    calc
      _ ≤ w.val.2-z.val.2 := hdiff
      _ = -(z.val.2-w.val.2) := by ring
      _ ≤ _ := neg_le_abs _
  · have ho : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    exact (show 6 ≤ z.val.2-w.val.2 from by
      unfold center at hz' hw'
      linarith only [hz'.1,hw'.2,ho]).trans (le_abs_self _)

theorem no_other_cone {j k : ℕ} {z : Strip} (hne : j ≠ k)
    (hz : z ∈ neighbourhood k) : z ∉ cone j := by
  intro hj
  have hn : (cone k).Nonempty := ⟨_, centre_in_cone k⟩
  have hd : 6 ≤ sInf ((euclideanDistance z) '' cone k) := by
    apply le_csInf (hn.image _)
    rintro _ ⟨w,hw,rfl⟩
    exact cones_separated hne hj hw
  exact (not_lt_of_ge hd) (hz.trans (by norm_num : (3:ℝ)<6))

theorem local_sum_cases (w : ℕ → Strip → V)
    (hzero : ∀ k z, z ∉ cone k → w k z = 0) (z : Strip) :
    (∃ k, (fun y ↦ ∑' j, w j y) =ᶠ[𝓝 z] w k) ∨
      ((fun y ↦ ∑' j, w j y) =ᶠ[𝓝 z] (fun _ ↦ (0:V))) := by
  by_cases hz : z ∈ ⋃ n, cone n
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    left
    refine ⟨k, ?_⟩
    filter_upwards [(neighbourhood_open k).mem_nhds (cone_subset_neighbourhood k hk)] with y hy
    exact tsum_eq_single k (fun j hj ↦ hzero j y (no_other_cone hj hy))
  · right
    filter_upwards [union_closed.isOpen_compl.mem_nhds hz] with y hy
    have heq (j : ℕ) : w j y = 0 := hzero j y (fun hj ↦ hy (mem_iUnion.mpr ⟨j,hj⟩))
    simp only [heq, tsum_zero]

theorem relative_sum_cases (w : ℕ → (ℝ × ℝ) → V)
    (hzero : ∀ k (y : Strip), y ∉ cone k → w k y.val = 0)
    (z : ℝ × ℝ) (hz : z ∈ Window 1) :
    (∃ k, (fun y ↦ ∑' j, w j y) =ᶠ[𝓝[Window 1] z] w k) ∨
      ((fun y ↦ ∑' j, w j y) =ᶠ[𝓝[Window 1] z] (fun _ ↦ (0:V))) := by
  rcases local_sum_cases (fun k y ↦ w k y.val) hzero ⟨z,hz⟩ with ⟨k,hk⟩ | hzero
  · left
    refine ⟨k, ?_⟩
    rw [nhdsWithin_eq_map_subtype_coe hz]
    exact hk
  · right
    rw [nhdsWithin_eq_map_subtype_coe hz]
    exact hzero

end MajdaGradientBlowup.TracedCones
