import MajdaGradientBlowup.Proofs.HigherAssembly
import MajdaGradientBlowup.Proofs.PacketWindow
import MajdaGradientBlowup.Proofs.Statement
import MajdaGradientBlowup.EnvelopeFinish

noncomputable section
open Set Filter MajdaGradientBlowup
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

abbrev SelectedLocalPackets := ∀ k : ℕ, SobolevLocalPacket (scale k) (freqParam k)

def selectedField (P : SelectedLocalPackets) (k : ℕ) : Field 3 := physical (P k).Y

private def selectedEnvelope (k : ℕ) : FinalConstruction.EnvelopeData (scale k) :=
  Classical.choice (Envelope.envelopeData_exists ⟨Datum.actual_scale_pos k, Datum.actual_scale_lt_one k⟩)

private theorem selected_past (P : SelectedLocalPackets) (k : ℕ) : scale k < (P k).τ :=
  past_window (P k) (selectedEnvelope k) ⟨Datum.actual_scale_pos k,Datum.actual_scale_lt_one k⟩
    (Scales.actual_frequency k).1 (Scales.actual_frequency k).2.le

private theorem selected_bounds (P : SelectedLocalPackets) : Higher.MemberBounds (selectedField P) := by
  intro k t ht x
  have h := onWindow (P k) (selectedEnvelope k)
    ⟨Datum.actual_scale_pos k,Datum.actual_scale_lt_one k⟩
    (Scales.actual_frequency k).1 (Scales.actual_frequency k).2.le ht x
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem selected_member_bounds (P : SelectedLocalPackets) : Higher.MemberBounds (selectedField P) :=
  selected_bounds P

private theorem selected_tracking (P : SelectedLocalPackets) :
    Higher.LeadingTracking (selectedField P) selectedEnvelope := by
  intro k t ht x
  have hτ : t ∈ Ico 0 (P k).τ := ⟨ht.1,ht.2.trans_lt (selected_past P k)⟩
  have hh : Higher.chartState (selectedField P k t x) = (P k).Y (t,x) := by
    change Geometry.chartEquiv.symm (Geometry.chartEquiv _) = _
    rw [Equiv.symm_apply_apply]
  rw [hh]
  change ‖gauge (P k).Y t x - _‖ ≤ 1
  rw [←(P k).pcoord _ hτ x]
  exact (onWindow (P k) (selectedEnvelope k)
    ⟨Datum.actual_scale_pos k,Datum.actual_scale_lt_one k⟩
    (Scales.actual_frequency k).1 (Scales.actual_frequency k).2.le ht x).2.2.2.2

private theorem selected_c2 (P : SelectedLocalPackets) (k : ℕ) (t : ℝ) (ht : Higher.InTime k t) :
    ContDiff ℝ 2 (selectedField P k t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rw [show selectedField P k 0=packetDatum (freqParam k) from funext (P k).solution.2.1]
    exact (Datum.packetDatum_smooth _).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  · have hdomain : ContDiffOn ℝ 2 (fun y : ℝ ↦ (P k).Y (t,y)) univ :=
      (P k).twice.comp (f := fun y : ℝ ↦ (t,y))
        (show ContDiffOn ℝ 2 (fun y : ℝ ↦ (t,y)) univ by fun_prop)
        (show MapsTo (fun y : ℝ ↦ (t,y)) (univ : Set ℝ) (domain (P k).τ) from
          fun _ _ ↦ ⟨⟨hpos,ht.2.trans_lt (selected_past P k)⟩,trivial⟩)
    exact (Geometry.chart_analytic.of_le le_top).comp (contDiffOn_univ.mp hdomain)

/-- Proposition 6.40 through the physical Sobolev proof. The single remaining input is the
family of local physical Sobolev trajectories. The proof establishes continuation, range,
tracking, support, plateau and spatial C² (including t=0) for those same trajectories. -/
theorem second_of_selected_local_packets (P : SelectedLocalPackets)
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) :
    ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (Higher.packedTime (selectedField P) t)) x‖) :=
  Higher.second_of_paper_packets selectedEnvelope (selected_bounds P) (selected_tracking P)
    (selected_c2 P) ht

/-- The spatial regularity needed by the mean value argument in Proposition 6.40
is a restriction of the already established joint regularity of Lemma 6.31. -/
theorem second_of_smooth_selected_packets (P : SelectedLocalPackets)
    (hSmooth : ∀ k, ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ ↦ selectedField P k z.1 z.2) (Icc 0 (scale k) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) :
    ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (Higher.packedTime (selectedField P) t)) x‖) := by
  apply Higher.second_of_paper_packets selectedEnvelope (selected_bounds P) (selected_tracking P) _ ht
  intro k τ hτ
  let slice : ℝ → ℝ × ℝ := fun x ↦ (τ,x)
  have hs : ContDiff ℝ 2 slice := by dsimp [slice]; fun_prop
  have hm : MapsTo slice (univ : Set ℝ) (Icc 0 (scale k) ×ˢ univ) :=
    fun _ _ ↦ ⟨hτ,trivial⟩
  have htwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)
  have h := ((hSmooth k).of_le htwo).comp hs.contDiffOn hm
  exact contDiffOn_univ.mp h

/-- The very sum appearing in the derivative conclusions is a solution of the physical PDE. -/
theorem selected_sum_solves (P : SelectedLocalPackets) :
    MajdaGradientBlowup.Proofs.C1SolutionOn univ flux datum (Higher.packedTime (selectedField P)) (Ico 0 1) := by
  let U := selectedField P
  let w := fun k t x ↦ U k (scale k*t) (scale k*(x-center k))
  have hinternal {t : ℝ} (ht : t ∈ Ico 0 1) (k : ℕ) : scale k*t ∈ Ico 0 (P k).τ :=
    ⟨mul_nonneg (Datum.actual_scale_pos k).le ht.1,
      (mul_le_of_le_one_right (Datum.actual_scale_pos k).le ht.2.le).trans_lt (selected_past P k)⟩
  have hcont (k : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ w k z.1 z.2) (Window 1) := by
    let Φ := fun z : ℝ × ℝ ↦ (scale k*z.1,scale k*(z.2-center k))
    have hφ : ContDiff ℝ 1 Φ := by dsimp [Φ]; fun_prop
    apply (P k).solution.1.comp hφ.contDiffOn
    exact fun z hz ↦ ⟨hinternal hz.1 k,trivial⟩
  have hPDE (k : ℕ) (t x : ℝ) (ht : t ∈ Ico 0 1) :
      HasDerivWithinAt (fun s ↦ w k s x)
        (-deriv (fun y ↦ flux (w k t y)) x) (Ico 0 1) t := by
    let y := scale k*(x-center k)
    have hi := ((P k).solution.2.2.1 _ (hinternal ht k) y).2
    have hs : HasDerivAt (fun t : ℝ ↦ scale k*t) (scale k) t := by
      simpa using (hasDerivAt_id t).const_mul (scale k)
    have hm : MapsTo (fun z : ℝ ↦ scale k*z) (Ico 0 1) (Ici 0) :=
      fun z hz ↦ mul_nonneg (Datum.actual_scale_pos k).le hz.1
    have hh := hi.scomp t hs.hasDerivWithinAt hm
    have he : deriv (fun z ↦ flux (w k t z)) x = scale k •
        deriv (fun z ↦ flux (U k (scale k*t) z)) y := by
      calc
        _ = deriv (fun z ↦ flux (U k (scale k*t) (scale k*z))) (x-center k) :=
          deriv_comp_sub_const _ _ _
        _ = _ := deriv_comp_mul_left (scale k) (fun z : ℝ ↦ flux (U k (scale k*t) z)) (x-center k)
    rw [he]
    simpa only [w,U,selectedField,y,Function.comp_def,zero_sub,smul_neg] using hh
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨k,hk⟩ := Higher.local_member (selected_bounds P) z.2
    apply (hcont k z hz).congr_of_eventuallyEq_of_mem _ hz
    have h := (continuous_snd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Window 1] z ≤ 𝓝 z)).eventually hk
    filter_upwards [h,self_mem_nhdsWithin] with v hv htime
    exact hv v.1 htime.1
  · intro x
    unfold Higher.packedTime datum
    apply tsum_congr
    intro k
    simpa only [mul_zero, selectedField] using (P k).solution.2.1 (scale k*(x-center k))
  · intro t ht x
    refine ⟨trivial,?_⟩
    obtain ⟨k,hk⟩ := Higher.local_member (selected_bounds P) x
    have hs : (fun y ↦ flux (Higher.packedTime U t y)) =ᶠ[𝓝 x] (fun y ↦ flux (w k t y)) :=
      hk.mono (fun y hy ↦ congrArg flux (hy t ht))
    rw [hs.deriv_eq]
    apply (hPDE k t x ht).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hk.self_of_nhds r hr

end MajdaGradientBlowup.Proofs.PaperRoute
