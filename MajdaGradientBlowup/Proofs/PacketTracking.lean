import MajdaGradientBlowup.Proofs.RegularPacket
import MajdaGradientBlowup.Proofs.OriginalBootstrap
import MajdaGradientBlowup.EnvelopeFinish
import MajdaGradientBlowup.FinalConstruction

/-! §§6.1--6.5. Start from the physical local solution promised by the Sobolev
input. This module never calls the characteristic construction of a physical solution. -/
noncomputable section
open Set Filter MajdaGradientBlowup MajdaGradientBlowup.Geometry MajdaGradientBlowup.Compatibility MajdaGradientBlowup.CharacteristicEstimates
open scoped ContDiff Topology BoundedContinuousFunction BigOperators

namespace MajdaGradientBlowup.Proofs.PaperRoute

private abbrev Err {S ε} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (t : ℝ) := P.p t - MajdaGradientBlowup.Proofs.Profiles.approxSup b.profile ε t

private theorem errEval {S ε} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (t x : ℝ) : Err P b t x =
      P.p t x - approxField ε (fun t ↦ b.profile t) t x := by
  change P.p t x - MajdaGradientBlowup.Proofs.Profiles.approxSup b.profile ε t x = _
  rw [MajdaGradientBlowup.Proofs.Profiles.approxSup_eval]

/-- The physical PDE gives the characteristic inequalities. The manuscript's running
space-time suprema are estimated with the weighted integrating factor, and the
result is applied to the spatial suprema at the indicated times. -/
theorem bootstrapWindow {S ε T : ℝ} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hsmall : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    (hT : T ∈ Icc 0 S) (havail : T < P.τ) :
    ∀ s ∈ Icc 0 T, size P.v s ≤ 16*ε*(Tracking.F s)^326400 ∧
      size (Err P b) s ≤ 1553184*ε*(Tracking.F s)^326402 ∧
      size P.v s ≤ 3/40 ∧ size (Err P b) s ≤ 1/2 ∧
      ε*Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
  have subτ : Icc 0 T ⊆ Ico 0 P.τ := fun t ht ↦ ⟨ht.1,ht.2.trans_lt havail⟩
  have subS : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT.2
  have hi {s x : ℝ} (hs : s ∈ Ioo 0 T) : (s,x) ∈ domain P.τ :=
    ⟨⟨hs.1,hs.2.trans havail⟩,trivial⟩
  apply MajdaGradientBlowup.Proofs.OriginalBootstrap.packet_tracking hT.1 hT.2 hS.2 hε hsmall P.Y
    (fun z ↦ P.p z.1 z.2) P.v (Err P b) (fun t ↦ b.profile t)
    (P.cv.mono subτ) ((P.cp.mono subτ).sub (MajdaGradientBlowup.Proofs.Profiles.approxSup_cont (b.continuous.mono subS) ε))
    (initial_v P) (initial_p P) b.initial (fun s hs x ↦ P.vcoord s (subτ hs) x)
    (fun s _ x ↦ errEval P b s x)
    (fun i x s hs ↦ b.along i x s ⟨hs.1,hs.2.trans_le hT.2⟩)
    (fun s hs x ↦ ((P.twice _ (hi (x := x) hs)).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hi hs))).differentiableAt (by norm_num))
    (fun s hs x i ↦ diff_p P (hi hs) i)
  intro r hr _ s hs x
  have hst : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le hr.2⟩
  exact ⟨(equations P (hi hst)).1,(equations P (hi hst)).2,actual_p P (hi hst)⟩

theorem properEstimates {S ε : ℝ} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402)
    {t : ℝ} (hs : t ∈ Icc 0 S) (ht : t < P.τ) (x : ℝ) :
    physical P.Y t x ∈ KS ∧ ‖physical P.Y t x‖ ≤ 2 ∧
    ‖P.p t x‖ ≤ 64*Tracking.F t ∧
    ‖P.p t x - Resonance.profile (b.profile t x) (x/ε) (t/ε)‖
      ≤ 1553184*ε*(Tracking.F t)^326402 + 80*ε*(Tracking.F t)^2 := by
  obtain ⟨_,hE,hV,hEsmall,_,hG⟩ := bootstrapWindow P b hS hε hf hs ht t ⟨hs.1,le_rfl⟩
  have hv := ((P.v t).norm_coe_le_norm x).trans hV
  have hτ : t ∈ Ico 0 P.τ := ⟨hs.1,ht⟩
  have hrepr := P.vcoord t hτ x
  have he : ‖P.p t x - approxField ε (fun t ↦ b.profile t) t x‖ ≤ size (Err P b) t := by
    rw [← errEval]
    exact (Err P b t).norm_coe_le_norm x
  have hp : ‖P.p t x‖ ≤ 64*Tracking.F t := by
    apply p_bound_of_error hε.le (Tracking.one_le_F ⟨hs.1,hs.2.trans_lt hS.2⟩) hG
      (b.bound t hs x) (errEval P b t x)
    exact ((Err P b t).norm_coe_le_norm x).trans (hEsmall.trans (by norm_num))
  refine ⟨⟨Bounds.base.mulVec (P.v t x),⟨P.v t x,by simpa [Metric.mem_closedBall,dist_zero_right] using hv,rfl⟩,
    congrArg Geometry.chart hrepr.symm⟩, ?_,hp,?_⟩
  · simpa only [physical,hrepr] using PacketInitial.physical_state_bound (P.v t x) hv
  · let a := approxField ε (fun t ↦ b.profile t) t x
    let g := Resonance.profile (b.profile t x) (x/ε) (t/ε)
    have hcorr : ‖a - g‖ ≤ 80*ε*(Tracking.F t)^2 := by
      apply (pi_norm_le_iff_of_nonempty _).2
      intro i
      change |Resonance.approximate (b.profile t x) (x/ε) (t/ε) ε i - g i| ≤ _
      have hi := Resonance.corrector_bound _ _ (b.bound t hs x) (x/ε) (t/ε) i
      simp only [g, Resonance.approximate, add_sub_cancel_left,abs_mul,abs_of_pos hε]
      nlinarith only [mul_le_mul_of_nonneg_left hi hε.le]
    calc
      _ ≤ ‖P.p t x - a‖ + ‖a-g‖ := by simpa only [dist_eq_norm] using dist_triangle (P.p t x) a g
      _ ≤ _ := add_le_add (he.trans hE) hcorr

private theorem spatial_diff {S ε : ℝ} (P : SobolevLocalPacket S ε) {t : ℝ}
    (ht : t ∈ Ico 0 P.τ) (x : ℝ) : DifferentiableAt ℝ (physical P.Y t) x := by
  have hm : MapsTo (fun y : ℝ ↦ (t,y)) (univ : Set ℝ) (Window P.τ) := fun _ _ ↦ ⟨ht,trivial⟩
  have hc : ContDiffOn ℝ 1 (physical P.Y t) univ :=
    P.solution.1.comp
      (show ContDiffOn ℝ 1 (fun y : ℝ ↦ (t,y)) univ by fun_prop) hm
  exact (contDiffOn_univ.mp hc).differentiable (by simp) x

/-- Both true derivatives in R81, including the right time derivative at the initial time. -/
theorem physicalDerivatives {S ε : ℝ} (P : SobolevLocalPacket S ε)
    {t : ℝ} (ht : t ∈ Ico 0 P.τ) (x : ℝ) :
    ‖deriv (physical P.Y t) x‖ ≤ 12*‖P.p t x‖ ∧
    ‖derivWithin (fun s ↦ physical P.Y s x) (Ici 0) t‖ ≤ 12*‖P.p t x‖ := by
  let Y := P.Y (t,x)
  let k := Geometry.coeff Y
  let w := deriv (physical P.Y t) x
  have hp : P.p t x = k.L.mulVec w := P.pcoord t ht x
  have hj := Geometry.Coeff.left_right_physical k ((zero_lt_one.trans (Geometry.chart_r_bounds Y).1).ne')
  have hw : (k.J*k.Rhat).mulVec (P.p t x) = w := by
    rw [hp,Matrix.mulVec_mulVec, mul_eq_one_comm.mp hj,Matrix.one_mulVec]
  constructor
  · calc
      ‖w‖ = ‖(k.J*k.Rhat).mulVec (P.p t x)‖ := congrArg norm hw.symm
      _ ≤ _ := Bounds.right_bound Y (P.p t x)
  · have hf := Geometry.physical_characteristic_basis Y (P.p t x)
    change fderiv ℝ Geometry.physicalFlux (physical P.Y t x) ((k.J*k.Rhat).mulVec (P.p t x)) =
      (k.J*k.Rhat).mulVec (Geometry.Coeff.speeds.mulVec (P.p t x)) at hf
    rw [Geometry.physicalFlux_eq_statement,hw] at hf
    have hfx := (Geometry.analyticFlux_statement.differentiable (by simp) (physical P.Y t x)).hasFDerivAt.comp_hasDerivAt x
      (spatial_diff P ht x).hasDerivAt
    have hd := ((P.solution.2.2.1 t ht x).2).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hd,zero_sub,norm_neg]
    change ‖deriv (flux ∘ physical P.Y t) x‖ ≤ _
    rw [hfx.deriv]
    change ‖fderiv ℝ flux (physical P.Y t x) w‖ ≤ _
    rw [hf]
    exact (Bounds.right_bound Y _).trans
      (mul_le_mul_of_nonneg_left (Bounds.speed_bound _) (by norm_num))

/-- The maximal-time contradiction of SP1 in the Sobolev proof, for a local
physical solution satisfying the stated external Sobolev input. -/
theorem past_window {S ε : ℝ} (P : SobolevLocalPacket S ε) (b : FinalConstruction.EnvelopeData S)
    (hS : S ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) :
    S < P.τ := by
  have hs {t : ℝ} (ht : t ∈ Ico 0 (min P.τ S)) : t ∈ Icc 0 S :=
    ⟨ht.1,(ht.2.trans_le (min_le_right _ _)).le⟩
  have hτ {t : ℝ} (ht : t ∈ Ico 0 (min P.τ S)) : t < P.τ := ht.2.trans_le (min_le_left _ _)
  have hK : ∀ t ∈ Ico 0 (min P.τ S), ∀ x, physical P.Y t x ∈ KS :=
    fun _ ht x ↦ (properEstimates P b hS hε hf (hs ht) (hτ ht) x).1
  have hdx : ∀ t ∈ Ico 0 (min P.τ S), ∀ x, ‖deriv (physical P.Y t) x‖ ≤ 768/(1-S) ∧
      ‖derivWithin (fun s ↦ physical P.Y s x) (Ici 0) t‖ ≤ 768/(1-S) := by
    intro t ht x
    have hp := (properEstimates P b hS hε hf (hs ht) (hτ ht) x).2.2.1
    have hts := (hs ht).2
    have hF : Tracking.F t ≤ (1-S)⁻¹ := inv_anti₀ (sub_pos.mpr hS.2) (sub_le_sub_left hts _)
    have h := physicalDerivatives P ⟨ht.1,hτ ht⟩ x
    have hpS : 12*‖P.p t x‖ ≤ 768/(1-S) := calc
      _ ≤ 12*(64*Tracking.F t) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = 768*Tracking.F t := by ring
      _ ≤ 768*(1-S)⁻¹ := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = _ := (div_eq_mul_inv _ _).symm
    exact ⟨h.1.trans hpS, h.2.trans hpS⟩
  obtain ⟨a,CK,ha,hC,hcomp,hcont,hEE⟩ := P.quoted_energy hK hdx
  apply SobolevContinuation.cannot_stop_by_S (physical P.Y) P.jets 3 P.τpos hS.2 ha hC
    P.integrands hcomp hcont hEE
  intro hfail
  exact P.quoted_CT hfail (fun t ht x ↦ hK t (by simpa [min_eq_left hfail] using ht) x)

end MajdaGradientBlowup.Proofs.PaperRoute
