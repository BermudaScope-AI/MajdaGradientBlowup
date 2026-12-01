import V10.HigherTracking
import MajdaLi.EnvelopeData
import MajdaLi.Cone

/-! The manuscript's higher derivative conclusions on the actual locally finite sum,
conditional only on the corresponding single-packet regularity and estimates. -/
noncomputable section
open Set Filter MajdaLi
open scoped Topology ContDiff BigOperators

namespace V10.Higher

/-- Recover the whole plateau (including its right-hand neighborhood of zero)
from the transported envelope, its datum, and the three amplitude equations. -/
theorem envelope_plateau {S τ y : ℝ} (b : FinalConstruction.EnvelopeData S)
    (hS : S < 1) (hτ : τ ∈ Icc 0 S) (hy : |y| ≤ 1-τ) :
    b.profile τ y 1 = 32/(1-τ) := by
  let g : ℝ × ℝ → V := fun w ↦ b.profile w.1 w.2
  have hmap : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Cone.backwardCone τ y) (Icc 0 S) :=
    fun w hw ↦ ⟨hw.1.1, hw.1.2.trans hτ.2⟩
  have hg : ContinuousOn g (Cone.backwardCone τ y) :=
    continuous_eval.comp_continuousOn
      ((b.continuous.comp continuous_fst.continuousOn hmap).prodMk continuous_snd.continuousOn)
  have hinit (z : ℝ) (hz : |z| ≤ 1) : g (0,z) = Resonance.mass := by
    change b.profile 0 z = _
    rw [b.initial]
    funext i
    simp [PacketInitial.b₀, Datum.cutoff_plateau hz]
  have henv : Cone.EnvelopeOn τ y g := by
    intro i x₀ s hs _
    obtain ⟨_,v,hder,hvi,_⟩ := b.along i x₀ s ⟨hs.1,hs.2.trans_le hτ.2⟩
    have hd := hder i
    rw [hvi] at hd
    convert hd using 1
    fin_cases i <;> rfl
  have h := congrFun (Cone.envelope_plateau hτ.1 (hτ.2.trans_lt hS) (by linarith)
    g hg hinit henv (τ,y) (Cone.vertex_mem hτ.1)) (1:Fin 3)
  simpa [g, Resonance.mass, Tracking.F, div_eq_mul_inv] using h

def packedTime (pack : ℕ → Field 3) (t x : ℝ) : V :=
  ∑' k : ℕ, pack k (scale k*t) (scale k*(x-center k))

def InTime (k : ℕ) (τ : ℝ) := τ ∈ Icc 0 (scale k)

/-- State and gradient upper bounds and finite propagation supplied for each single packet.
The same family is used in the hypotheses about tracking and in the output packedTime. -/
def MemberBounds (pack : ℕ → Field 3) : Prop :=
  ∀ k τ, InTime k τ → ∀ y, ‖pack k τ y‖ ≤ 2 ∧
    ‖deriv (pack k τ) y‖ ≤ 768/(1-τ) ∧ (3+τ < |y| → pack k τ y=0)

def LeadingTracking (pack : ℕ → Field 3) (b : ∀ k, FinalConstruction.EnvelopeData (scale k)) : Prop :=
  ∀ k τ, InTime k τ → ∀ y,
    ‖(Geometry.coeff (chartState (pack k τ y))).L.mulVec (deriv (pack k τ) y) -
      Resonance.profile ((b k).profile τ y) (y/freqParam k) (τ/freqParam k)‖ ≤ 1

private theorem inTime {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) (k : ℕ) : InTime k (scale k*t) :=
  ⟨mul_nonneg (Datum.actual_scale_pos k).le ht.1,
    mul_le_of_le_one_right (Datum.actual_scale_pos k).le ht.2.le⟩

private def band (k : ℕ) := Scales.packetBand (k+1)

private theorem zero_outside {pack : ℕ → Field 3} (bounds : MemberBounds pack)
    {t x : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) {k : ℕ} (hx : x ∉ band k) :
    pack k (scale k*t) (scale k*(x-center k)) = 0 := by
  apply ((bounds k _ (inTime ht k) _).2.2)
  by_contra! hh
  apply hx
  apply Scales.scaled_support_radius (by omega) ht.2.le
  simpa only [Scales.scale_succ_eq,Nat.cast_add,Nat.cast_one,MajdaLi.center] using hh

private theorem isolated (x : ℝ) : ∃ k, ∀ j, j≠k → x ∉ band j := by
  by_cases h : ∃ k, x ∈ band k
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,fun j hj hx ↦ (disjoint_left.1 (Scales.packetBand_disjoint
      (by omega : k+1 ≠ j+1))) hk hx⟩
  · exact ⟨0,fun j _ hx ↦ h ⟨j,hx⟩⟩

/-- The spatial neighborhood works for all times on the half-open strip at once. -/
theorem local_member {pack : ℕ → Field 3} (bounds : MemberBounds pack) (x : ℝ) :
    ∃ k, ∀ᶠ y in 𝓝 x, ∀ t ∈ Ico 0 (1:ℝ),
      packedTime pack t y = pack k (scale k*t) (scale k*(y-center k)) := by
  obtain ⟨k,hk⟩ := isolated x
  have hlf : LocallyFinite band := by
    change LocallyFinite (fun k : ℕ ↦ Scales.packetBand (k+1))
    simpa only [Scales.packetBand_succ_eq] using Scales.actual_bands_locallyFinite
  refine ⟨k,?_⟩
  filter_upwards [hlf.eventually_subset (fun _ ↦ isClosed_Icc) x] with y hy t ht
  unfold packedTime
  apply tsum_eq_single k
  exact fun j hj ↦ zero_outside bounds ht (fun hjy ↦ hk j hj (hy hjy))

private theorem piece {pack : ℕ → Field 3} (bounds : MemberBounds pack)
    {t x : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) {k : ℕ} (h : ∀ j, j≠k → x ∉ band j) :
    packedTime pack t =ᶠ[𝓝 x] (fun z ↦ pack k (scale k*t) (scale k*(z-center k))) := by
  have hlf : LocallyFinite band := by
    change LocallyFinite (fun k : ℕ ↦ Scales.packetBand (k+1))
    simpa only [Scales.packetBand_succ_eq] using Scales.actual_bands_locallyFinite
  filter_upwards [hlf.eventually_subset (fun _ ↦ isClosed_Icc) x] with z hz
  unfold packedTime
  apply tsum_eq_single k
  exact fun j hj ↦ zero_outside bounds ht (fun hjz ↦ h j hj (hz hjz))

private theorem near_center {pack : ℕ → Field 3} (bounds : MemberBounds pack)
    (k : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (1:ℝ)) (x : ℝ) (hx : |scale k*(x-center k)| ≤ 1) :
    packedTime pack t =ᶠ[𝓝 x] (fun z ↦ pack k (scale k*t) (scale k*(z-center k))) := by
  have hb : x ∈ band k := by
    apply Scales.scaled_support_radius (by omega) (t := 0) (by norm_num)
    simp only [Scales.scale_succ_eq,mul_zero,add_zero,Nat.cast_add,Nat.cast_one]
    change |scale k*(x-center k)| ≤ 3
    linarith
  apply piece bounds ht
  exact fun j hj hxj ↦ (disjoint_left.1 (Scales.packetBand_disjoint
    (by omega : k+1 ≠ j+1))) hb hxj

private theorem regular_slice {pack : ℕ → Field 3} (bounds : MemberBounds pack)
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) {n : ℕ∞ω}
    (hs : ∀ k, ContDiff ℝ n (pack k (scale k*t))) : ContDiff ℝ n (packedTime pack t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨k,hk⟩ := isolated x
  have h : ContDiff ℝ n (fun z ↦ pack k (scale k*t) (scale k*(z-center k))) :=
    (hs k).comp (by fun_prop)
  exact h.contDiffAt.congr_of_eventuallyEq (piece bounds ht hk)

private theorem bounded_slice {pack : ℕ → Field 3} (bounds : MemberBounds pack)
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) (x : ℝ) :
    ‖packedTime pack t x‖ ≤ 2 ∧ ‖deriv (packedTime pack t) x‖ ≤ 768/(1-t) := by
  obtain ⟨k,hk⟩ := isolated x
  have h := piece bounds ht hk
  have hz := bounds k _ (inTime ht k) (scale k*(x-center k))
  refine ⟨h.eq_of_nhds ▸ hz.1,?_⟩
  rw [h.deriv_eq]
  have hd : deriv (fun z ↦ pack k (scale k*t) (scale k*(z-center k))) x =
      scale k • deriv (pack k (scale k*t)) (scale k*(x-center k)) := by
    calc
      _ = deriv (fun z ↦ pack k (scale k*t) (scale k*z)) (x-center k) := deriv_comp_sub_const _ _ _
      _ = _ := deriv_comp_mul_left _ _ _
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos (Datum.actual_scale_pos k)]
  have hst : scale k * t ≤ t := by
    simpa using mul_le_mul_of_nonneg_right (Datum.actual_scale_lt_one k).le ht.1
  have ha : 0 < 1-scale k*t := by linarith [ht.2]
  have hh : scale k/(1-scale k*t) ≤ 1/(1-t) :=
    (div_le_div_iff₀ ha (sub_pos.mpr ht.2)).mpr (by nlinarith only [(Datum.actual_scale_lt_one k).le])
  calc
    _ ≤ scale k*(768/(1-scale k*t)) :=
      mul_le_mul_of_nonneg_left hz.2.1 (Datum.actual_scale_pos k).le
    _ = 768*(scale k/(1-scale k*t)) := by ring
    _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤768)

/-- Proposition 6.40, applied to the exact packet sum rather than unrelated profile values.
Only the previously proved constituent single-packet bounds, tracking and spatial C² regularity
are needed. The envelope plateau is derived here from the amplitude equations. -/
theorem second_of_paper_packets {pack : ℕ → Field 3}
    (b : ∀ k, FinalConstruction.EnvelopeData (scale k)) (bounds : MemberBounds pack)
    (track : LeadingTracking pack b) (smooth : ∀ k τ, InTime k τ → ContDiff ℝ 2 (pack k τ))
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) :
    ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (packedTime pack t)) x‖) := by
  have jump := two_point_jump_of_tracking (packedTime pack) pack (fun k τ y ↦ (b k).profile τ y)
    (near_center bounds) track
    (fun k τ hτ y hy ↦ envelope_plateau (b k) (Datum.actual_scale_lt_one k) hτ hy) ht
  exact second_unbounded_of_two_point_jump (regular_slice bounds ht
    (fun k ↦ smooth k _ (inTime ht k))) (fun x ↦ (bounded_slice bounds ht x).2) jump

end V10.Higher
