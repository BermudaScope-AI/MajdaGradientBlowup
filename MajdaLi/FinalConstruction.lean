import MajdaLi.EnvelopeData
import MajdaLi.AugmentedSolution
import MajdaLi.Packets
import MajdaLi.Cone

noncomputable section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction BigOperators ContDiff
open MajdaLi.Transport MajdaLi.CharacteristicEstimates MajdaLi.Drivers

namespace MajdaLi.FinalConstruction

private def cx (k : ℝ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x ↦ Real.cos (k*x)) (by fun_prop) 1 (fun x ↦ Real.abs_cos_le_one _)
private def sx (k : ℝ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x ↦ Real.sin (k*x)) (by fun_prop) 1 (fun x ↦ Real.abs_sin_le_one _)

private def cosMode (j : Fin 6) (ε t : ℝ) : ℝ →ᵇ ℝ :=
  Real.cos (Resonance.frequency j*(t/ε)) • cx (Resonance.wave j/ε) -
    Real.sin (Resonance.frequency j*(t/ε)) • sx (Resonance.wave j/ε)

private def sinMode (j : Fin 6) (ε t : ℝ) : ℝ →ᵇ ℝ :=
  Real.cos (Resonance.frequency j*(t/ε)) • sx (Resonance.wave j/ε) +
    Real.sin (Resonance.frequency j*(t/ε)) • cx (Resonance.wave j/ε)

private theorem cosMode_eval (j : Fin 6) (ε t x : ℝ) :
    cosMode j ε t x = Real.cos (Resonance.mode j (x/ε) (t/ε)) := by
  change Real.cos _ * Real.cos _ - Real.sin _ * Real.sin _ = _
  rw [Resonance.mode, Real.cos_add, show Resonance.wave j / ε * x = Resonance.wave j * (x/ε) by ring]
  ring

private theorem sinMode_eval (j : Fin 6) (ε t x : ℝ) :
    sinMode j ε t x = Real.sin (Resonance.mode j (x/ε) (t/ε)) := by
  change Real.cos _ * Real.sin _ + Real.sin _ * Real.cos _ = _
  rw [Resonance.mode, Real.sin_add, show Resonance.wave j / ε * x = Resonance.wave j * (x/ε) by ring]
  ring

private theorem cosMode_cont (j : Fin 6) (ε : ℝ) : Continuous (cosMode j ε) := by
  unfold cosMode
  fun_prop

private theorem sinMode_cont (j : Fin 6) (ε : ℝ) : Continuous (sinMode j ε) := by
  unfold sinMode
  fun_prop

private def coeffBCF (b : ℝ →ᵇ V) (j : Fin 6) : ℝ →ᵇ ℝ :=
  let u := coordBCF b
  ![(1/32 : ℝ) • (u 1*u 2), (1/8 : ℝ) • (u 0*u 2), (1/32 : ℝ) • (u 0*u 1),
    (1/32 : ℝ) • (u 0*u 1), (1/8 : ℝ) • (u 0*u 2), (1/32 : ℝ) • (u 1*u 2)] j

private theorem coeffBCF_eval (b : ℝ →ᵇ V) (j : Fin 6) (x : ℝ) :
    coeffBCF b j x = Resonance.coeff (b x) j := by
  fin_cases j <;> simp [coeffBCF, Resonance.coeff, coordBCF, smul_eq_mul] <;> ring

private theorem coeffBCF_cont (j : Fin 6) : Continuous (fun b : ℝ →ᵇ V ↦ coeffBCF b j) := by
  have h (i k : Fin 3) (c : ℝ) : Continuous (fun b : ℝ →ᵇ V ↦ c • (coordBCF b i * coordBCF b k)) :=
    ((coordBCF_continuous i).mul (coordBCF_continuous k)).const_smul c
  fin_cases j <;> exact h _ _ _

private def approxSup (b : Profiles) (ε t : ℝ) : ℝ →ᵇ V :=
  packBCF fun i ↦ coordBCF (b t) i * cosMode (Resonance.carrier i) ε t + ε •
    ∑ j : Fin 6, (Resonance.rate i j)⁻¹ • (coeffBCF (b t) j * sinMode j ε t)

private theorem approxSup_eval (b : Profiles) (ε t x : ℝ) :
    approxSup b ε t x = approxField ε (fun t ↦ b t) t x := by
  ext i
  change (coordBCF (b t) i * cosMode (Resonance.carrier i) ε t +
    ε • ∑ j : Fin 6, (Resonance.rate i j)⁻¹ • (coeffBCF (b t) j * sinMode j ε t)) x = _
  simp [approxField, Resonance.approximate, Resonance.profile, Resonance.corrector, cosMode_eval,
    sinMode_eval, coeffBCF_eval, coordBCF, div_eq_inv_mul, smul_eq_mul, mul_assoc]

private theorem approxSup_cont {b : Profiles} {I : Set ℝ} (hb : ContinuousOn b I) (ε : ℝ) :
    ContinuousOn (approxSup b ε) I := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (((coordBCF_continuous i).comp_continuousOn hb).mul (cosMode_cont _ ε).continuousOn).add
    ((continuousOn_finsetSum Finset.univ fun j _ ↦
      (((coeffBCF_cont j).comp_continuousOn hb).mul
        (sinMode_cont j ε).continuousOn).const_smul (Resonance.rate i j)⁻¹).const_smul ε)

private def vProfile {v₀ S r hr} (e : CutEvolution v₀ S r hr) (t : ℝ) : ℝ →ᵇ V :=
  packBCF fun i ↦ ∑ j : Fin 3, Bounds.baseInv i j • coordBCF (e.supProfile t) (j.castAdd 3)

private def pProfile {v₀ S r hr} (e : CutEvolution v₀ S r hr) (t : ℝ) : ℝ →ᵇ V :=
  packBCF fun i ↦ coordBCF (e.supProfile t) (Fin.natAdd 3 i)

private theorem vProfile_eval {v₀ S r hr} (e : CutEvolution v₀ S r hr) (t x : ℝ) :
    vProfile e t x = Bounds.baseInv.mulVec (Yfield e.q (t,x)) := by
  ext i
  change (∑ j : Fin 3, Bounds.baseInv i j • coordBCF (e.supProfile t) (j.castAdd 3)) x = _
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  change (∑ j : Fin 3, Bounds.baseInv i j * e.supProfile t x (j.castAdd 3)) =
    ∑ j : Fin 3, Bounds.baseInv i j * Yfield e.q (t,x) j
  rw [e.sup_eq]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> rfl

private theorem state_profile {v₀ S r hr} (e : CutEvolution v₀ S r hr) (t x : ℝ) :
    Yfield e.q (t,x) = Bounds.base.mulVec (vProfile e t x) := by
  rw [vProfile_eval, Matrix.mulVec_mulVec]
  have h := Geometry.Coeff.left_right (Geometry.coeff 0)
    (ne_of_gt (lt_trans zero_lt_one (Geometry.chart_r_bounds _).1))
  rw [show Bounds.base*Bounds.baseInv=1 from mul_eq_one_comm.mp h, Matrix.one_mulVec]

private theorem pProfile_eval {v₀ S r hr} (e : CutEvolution v₀ S r hr) (t x : ℝ) :
    pProfile e t x = pfield e.q (t,x) := by
  ext i
  change e.supProfile t x (Fin.natAdd 3 i) = _
  rw [e.sup_eq]
  fin_cases i <;> rfl

private theorem vProfile_cont {v₀ S r hr} (e : CutEvolution v₀ S r hr) :
    ContinuousOn (vProfile e) (Ioo e.left e.right) := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_finsetSum Finset.univ (fun j _ ↦
    ((coordBCF_continuous (j.castAdd 3)).comp_continuousOn e.sup_continuous).const_smul (Bounds.baseInv i j))

private theorem pProfile_cont {v₀ S r hr} (e : CutEvolution v₀ S r hr) :
    ContinuousOn (pProfile e) (Ioo e.left e.right) :=
  packBCF_lip.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
    (coordBCF_continuous (Fin.natAdd 3 i)).comp_continuousOn e.sup_continuous)

private theorem jet_value (ε x : ℝ) : (sample (PacketInitial.augmentedJet ε) x).1 =
    PacketInitial.augmented₀ ε x := funext (PacketInitial.augmentedJet_value ε x)

private theorem initialY (ε x : ℝ) : Ypart (PacketInitial.augmented₀ ε x) = PacketInitial.Y₀ ε x := by
  ext i
  fin_cases i <;> rfl

private theorem initialP (ε x : ℝ) : ppart (PacketInitial.augmented₀ ε x) = PacketInitial.p₀ ε x := by
  ext i
  fin_cases i <;> rfl

theorem packet_compatible (ε : ℝ) : CompatibleData (PacketInitial.augmentedJet ε) := by
  intro x
  have h : HasDerivAt (fun y ↦ Ypart (sample (PacketInitial.augmentedJet ε) y).1)
      (Ypart (sample (PacketInitial.augmentedJet ε) x).2) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ((PacketInitial.augmentedJet ε) 0).property x
    · exact ((PacketInitial.augmentedJet ε) 1).property x
    · exact ((PacketInitial.augmentedJet ε) 2).property x
  have he : (fun y ↦ Ypart (sample (PacketInitial.augmentedJet ε) y).1) = PacketInitial.Y₀ ε := by
    funext y
    rw [jet_value, initialY]
  rw [he] at h
  rw [jet_value, initialY, initialP, ← h.deriv, PacketInitial.initial_projection]

theorem packet_physical_datum (ε : ℝ) : physicalDatum (PacketInitial.augmentedJet ε) = packetDatum ε := by
  funext x
  unfold physicalDatum
  rw [jet_value, initialY, PacketInitial.physical_initial]

private def R (S : ℝ) := 128*Tracking.F S

private def errorProfile {v₀ S r hr} (e : CutEvolution v₀ S r hr) (b : EnvelopeData S)
    (ε : ℝ) (t : ℝ) := pProfile e t - approxSup b.profile ε t

private theorem error_eval {v₀ S r hr} (e : CutEvolution v₀ S r hr) (b : EnvelopeData S)
    (ε t x : ℝ) : errorProfile e b ε t x =
      pfield e.q (t,x) - approxField ε (fun t ↦ b.profile t) t x := by
  change pProfile e t x - approxSup b.profile ε t x = _
  rw [pProfile_eval, approxSup_eval]

private theorem F_le {s S : ℝ} (h : s ≤ S) (hS : S < 1) : Tracking.F s ≤ Tracking.F S := by
  unfold Tracking.F
  exact inv_anti₀ (sub_pos.mpr hS) (by linarith)

private theorem p_bound {v₀ S r hr} (e : CutEvolution v₀ S r hr) (b : EnvelopeData S)
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Icc 0 S) (hS : S < 1)
    (hsmall : 80*ε*(Tracking.F s)^2 ≤ 1/2) (he : size (errorProfile e b ε) s ≤ 1) (x : ℝ) :
    ‖pfield e.q (s,x)‖ ≤ 64*Tracking.F s := by
  exact p_bound_of_error hε.le (Tracking.one_le_F ⟨hs.1,hs.2.trans_lt hS⟩) hsmall (b.bound s hs x)
    (error_eval e b ε s x) (((errorProfile e b ε s).norm_coe_le_norm x).trans he)

private theorem six_le (q : State 6) {A : ℝ} (hY : ‖Ypart q‖ ≤ A) (hp : ‖ppart q‖ ≤ A) : ‖q‖ ≤ A := by
  apply (pi_norm_le_iff_of_nonempty _).2
  intro i
  fin_cases i
  · exact (norm_le_pi_norm (Ypart q) 0).trans hY
  · exact (norm_le_pi_norm (Ypart q) 1).trans hY
  · exact (norm_le_pi_norm (Ypart q) 2).trans hY
  · exact (norm_le_pi_norm (ppart q) 0).trans hp
  · exact (norm_le_pi_norm (ppart q) 1).trans hp
  · exact (norm_le_pi_norm (ppart q) 2).trans hp

private theorem inside_of_sizes {v₀ S hr} (e : CutEvolution v₀ S (R S) hr) (b : EnvelopeData S)
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Icc 0 S) (hS : S < 1) (hv : size (vProfile e) s ≤ 3/20)
    (hsmall : 80*ε*(Tracking.F s)^2 ≤ 1/2) (he : size (errorProfile e b ε) s ≤ 1) :
    s ∈ Inside e.q (R S) := by
  have hF := Tracking.one_le_F (show S ∈ Ico 0 1 from ⟨hs.1.trans hs.2,hS⟩)
  refine ⟨64*Tracking.F S, by dsimp [R]; linarith, fun x ↦ six_le _ ?_ ?_⟩
  · change ‖Yfield e.q (s,x)‖ ≤ _
    rw [state_profile e s x]
    have H := (Bounds.base_bound _).trans (mul_le_mul_of_nonneg_left
      (((vProfile e s).norm_coe_le_norm x).trans hv) (by norm_num))
    linarith only [H,hF]
  · exact (p_bound e b hε hs hS hsmall he x).trans (mul_le_mul_of_nonneg_left (F_le hs.2 hS) (by norm_num))

private theorem packet_bounds {S ε : ℝ} {hr} (e : CutEvolution (PacketInitial.augmentedJet ε) S (R S) hr)
    (b : EnvelopeData S) (hS : S ∈ Ioo 0 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ)*(1-S)^326402) :
    ∀ s ∈ Icc 0 S, size (vProfile e) s ≤ 3/40 ∧ size (errorProfile e b ε) s ≤ 1/2 ∧
      80*ε*(Tracking.F s)^2 ≤ 1/2 := by
  have hi (x : ℝ) : e.q (0,x) = PacketInitial.augmented₀ ε x :=
    (funext (e.initial x)).trans (jet_value ε x)
  have hm : Icc 0 S ⊆ Ioo e.left e.right := fun t ht ↦
    ⟨lt_of_lt_of_le e.left_neg ht.1, lt_of_le_of_lt ht.2 e.beyond⟩
  have hY := yfield_C1 e.smooth
  have hp := pfield_C1 e.smooth
  have hn {s x : ℝ} (hs : s ∈ Ioo 0 S) : Ioo e.left e.right ×ˢ (univ : Set ℝ) ∈ 𝓝 (s,x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hm (Ioo_subset_Icc_self hs),trivial⟩
  have hEcont : ContinuousOn (errorProfile e b ε) (Icc 0 S) :=
    ((pProfile_cont e).mono hm).sub (approxSup_cont b.continuous ε)
  have hinitV (x : ℝ) : vProfile e 0 x = PacketInitial.v₀ ε x := by
    rw [vProfile_eval]
    change Bounds.baseInv.mulVec (Ypart (e.q (0,x))) = _
    rw [hi, initialY, PacketInitial.Y₀, Bounds.base_cancel]
  have hinitP (x : ℝ) : pfield e.q (0,x) = PacketInitial.p₀ ε x := by
    change ppart (e.q (0,x)) = _
    rw [hi, initialP]
  have ht := PacketInitial.packet_tracking hS.1.le le_rfl hS.2 hε hf (Yfield e.q) (pfield e.q)
    (vProfile e) (errorProfile e b ε) (fun t ↦ b.profile t) ((vProfile_cont e).mono hm) hEcont
    hinitV hinitP b.initial (fun s _ x ↦ state_profile e s x) (fun s _ x ↦ error_eval e b ε s x)
    b.along (fun s hs x ↦ ((hY _ ⟨hm (Ioo_subset_Icc_self hs),trivial⟩).contDiffAt
      (hn hs)).differentiableAt one_ne_zero)
    (fun s hs x i ↦ ((((contDiffOn_pi.mp hp) i) _ ⟨hm (Ioo_subset_Icc_self hs),trivial⟩).contDiffAt
      (hn hs)).differentiableAt one_ne_zero)
  have hevol (u) (hu : u ∈ Icc 0 S)
      (hstrict : ∀ s ∈ Icc 0 u, size (vProfile e) s < 3/20 ∧ size (errorProfile e b ε) s < 1) :
      ∀ s ∈ Ioo 0 u, ∀ x, Compatibility.TimeEquation (Yfield e.q) (pfield e.q) (s,x) ∧
        Compatibility.GradientEquation (Yfield e.q) (pfield e.q) (s,x) ∧
        pfield e.q (s,x) = Compatibility.actualGradient (Yfield e.q) (s,x) := by
    let I := Ioo e.left e.right ∩ Inside e.q (R S)
    have hinside (s) (hs : s ∈ Icc 0 u) : s ∈ I := by
      have hss : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans hu.2⟩
      have hF := Tracking.threshold_power (n := 2) hss hS.2 hε.le hf (by decide)
      exact ⟨hm hss, inside_of_sizes e b hε hss hS.2 (hstrict s hs).1.le
        (by rw [mul_assoc]; linarith only [hF]) (hstrict s hs).2.le⟩
    have ho : IsOpen (I ×ˢ (univ : Set ℝ)) := e.inside_open.prod isOpen_univ
    have hsub : I ×ˢ (univ : Set ℝ) ⊆ Ioo e.left e.right ×ˢ univ := fun _ h ↦ ⟨h.1.1,h.2⟩
    have hb (z) (hz : z ∈ I ×ˢ (univ : Set ℝ)) : ‖e.q z‖ ≤ R S := by
      obtain ⟨C,hC,hx⟩ := hz.1.2
      exact (hx _).trans hC.le
    intro s hs x
    have hsu := Ioo_subset_Icc_self hs
    have hz : (s,x) ∈ I ×ˢ (univ : Set ℝ) := ⟨hinside s hsu,trivial⟩
    have hder := (((yfield_C1 e.smooth) _ (hsub hz)).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hsub hz))).differentiableAt one_ne_zero
    have H := equations_when_uncut hr hder (hb _ hz) (e.equation s (hsub hz).1 x)
    have HC := (e.recover_from_zero hS.1.le (packet_compatible ε) ho hsub hb u x
      (fun s hs ↦ ⟨hinside s hs,trivial⟩) s hsu).1
    exact ⟨H.1,H.2,(sub_eq_zero.mp HC).symm⟩
  intro s hs
  have H := ht hevol s hs
  exact ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.2⟩

private theorem packet_support {S ε : ℝ} {hr}
    (e : CutEvolution (PacketInitial.augmentedJet ε) S (R S) hr)
    (room : ∀ s ∈ Icc 0 S, s ∈ Inside e.q (R S))
    {T X : ℝ} (hT : T ∈ Icc 0 S) (hout : 3+T < |X|) : physicalField e T X = 0 := by
  let W := Ioo e.left e.right ×ˢ (univ : Set ℝ)
  have ho : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hw {z : Compatibility.TX} (hz : z.1 ∈ Icc 0 T) : z ∈ W :=
    ⟨⟨lt_of_lt_of_le e.left_neg hz.1, lt_of_le_of_lt (hz.2.trans hT.2) e.beyond⟩,trivial⟩
  have hsub : Cone.backwardCone T X ⊆ W := fun _ hz ↦ hw hz.1
  have hY := yfield_C1 e.smooth
  have hp := pfield_C1 e.smooth
  have hd {z : Compatibility.TX} (hz : z.1 ∈ Icc 0 T) :=
    ((hY z (hw hz)).contDiffAt (ho.mem_nhds (hw hz))).differentiableAt one_ne_zero
  have hi (y : ℝ) : e.q (0,y) = PacketInitial.augmented₀ ε y :=
    (funext (e.initial y)).trans (jet_value ε y)
  have heq {z : Compatibility.TX} (hz : z.1 ∈ Icc 0 T) :
      Compatibility.TimeEquation (Yfield e.q) (pfield e.q) z ∧
        Compatibility.GradientEquation (Yfield e.q) (pfield e.q) z := by
    obtain ⟨C,hC,hx⟩ := room z.1 ⟨hz.1,hz.2.trans hT.2⟩
    exact equations_when_uncut hr (hd hz) ((hx z.2).trans hC.le) (e.equation z.1 (hw hz).1 z.2)
  have hz := Cone.gradient_zero_outside hT.1 hout (Yfield e.q) (pfield e.q)
    (hp.continuousOn.mono hsub) (fun y hy ↦ by
      change ppart (e.q (0,y)) = 0
      rw [hi, initialP]
      exact (PacketInitial.initial_zero_outside ε y hy).2.1)
    (fun i x₀ s hs hcone ↦ ((((contDiffOn_pi.mp hp) i) _ (hsub hcone)).contDiffAt
      (ho.mem_nhds (hsub hcone))).differentiableAt one_ne_zero)
    (fun z hz _ ↦ (heq hz.1).2)
  have hbase : Yfield e.q (0,X) = 0 := by
    change Ypart (e.q (0,X)) = 0
    rw [hi,initialY]
    exact (PacketInitial.initial_zero_outside ε X (by linarith only [hout,hT.1])).1
  exact (Cone.chart_zero_outside hT.1 (Yfield e.q) (pfield e.q)
    (hY.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ hw hs)) hbase
    (fun s hs ↦ hd (Ioo_subset_Icc_self hs)) (fun s hs ↦ (heq (Ioo_subset_Icc_self hs)).1) hz).2

/-- Constructive reduction of the actual single-packet theorem. The sole remaining input
is the envelope on each time interval, with the explicit data in EnvelopeData. -/
theorem singlePackets_of_envelopes (henv : ∀ S ∈ Ioo (0 : ℝ) 1, Nonempty (EnvelopeData S)) :
    SinglePackets := by
  intro S hS ε hε hf
  obtain ⟨b⟩ := henv S hS
  have hr : 0 < R S := mul_pos (by norm_num) (Tracking.F_pos hS.2)
  obtain ⟨e⟩ := exists_cutEvolution (PacketInitial.augmentedJet ε) S (R S) hS.1 hr
  have hb := packet_bounds e b hS hε hf
  have hroom (s) (hs : s ∈ Icc 0 S) : s ∈ Inside e.q (R S) := by
    obtain ⟨hV,hE,hcorr⟩ := hb s hs
    exact inside_of_sizes e b hε hs hS.2 (hV.trans (by norm_num)) hcorr (hE.trans (by norm_num))
  obtain ⟨τ,hτ,hcl,hproj⟩ := e.classical_past hS.1.le (packet_compatible ε) hroom
  rw [packet_physical_datum] at hcl
  refine ⟨τ,physicalField e,hτ,hcl,?_⟩
  intro t ht
  obtain ⟨hV,hE,hsmall⟩ := hb t ht
  have he (x : ℝ) : ‖pfield e.q (t,x) - approxField ε (fun t ↦ b.profile t) t x‖ ≤ 1/2 := by
    rw [← error_eval e b ε]
    exact ((errorProfile e b ε t).norm_coe_le_norm x).trans hE
  constructor
  · have hm : ‖pfield e.q (t,0) - Resonance.approximate (b.profile t 0) 0 (t/ε) ε‖ ≤ 1/2 := by
      simpa only [approxField, zero_div] using he 0
    have H := PacketInitial.gradient_lower (Yfield e.q (t,0)) (deriv (physicalField e t) 0)
      (pfield e.q (t,0)) (b.profile t 0) hε.le (hproj t ht 0).symm
      (b.center t ht) (b.bound t ht 0) hsmall hm
    simpa only [Tracking.F, div_eq_mul_inv] using H
  · intro x
    have Hstate := PacketInitial.physical_state_bound (vProfile e t x)
      (((vProfile e t).norm_coe_le_norm x).trans hV)
    rw [← state_profile] at Hstate
    have Hp := p_bound e b hε ht hS.2 hsmall (hE.trans (by norm_num)) x
    have Hx := PacketInitial.gradient_upper_projected (Yfield e.q (t,x)) (deriv (physicalField e t) x)
      (pfield e.q (t,x)) (hproj t ht x).symm Hp
    refine ⟨Hstate, ?_, packet_support e hroom ht⟩
    simpa only [Tracking.F, div_eq_mul_inv] using Hx


/-- The exact state compact used in the supplied paper, in normalized chart coordinates. -/
def paperCompact (radius : ℝ) : Set V :=
  Geometry.chart '' ((fun v : V ↦ Bounds.base.mulVec v) '' Metric.closedBall 0 radius)

/-- The original single-packet estimates together with membership in the paper's exact half compact,
all for the same physical solution. -/
def ExactSinglePackets : Prop :=
  ∀ S ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ (1/3106368 : ℝ)*(1-S)^326402 →
    ∃ (τ : ℝ) (u : Field 3), S < τ ∧ Classical univ flux (fun _ ↦ 0) (packetDatum ε) u τ ∧
      (∀ t ∈ Icc 0 S,
        ((32/(1-t)-1)/6 ≤ ‖deriv (u t) 0‖) ∧
        (∀ x, ‖u t x‖ ≤ 2 ∧ ‖deriv (u t) x‖ ≤ 768/(1-t) ∧
          (3+t < |x| → u t x = 0))) ∧
      ∀ t ∈ Icc 0 S, ∀ x, u t x ∈ paperCompact (3/40)

/-- The cutoff-characteristic construction yields the exact compact range of the paper;
no packet-existence or state-containment hypothesis is introduced here. -/
theorem exact_singlePackets_of_envelopes
    (henv : ∀ S ∈ Ioo (0 : ℝ) 1, Nonempty (EnvelopeData S)) : ExactSinglePackets := by
  intro S hS ε hε hf
  obtain ⟨b⟩ := henv S hS
  have hr : 0 < R S := mul_pos (by norm_num) (Tracking.F_pos hS.2)
  obtain ⟨e⟩ := exists_cutEvolution (PacketInitial.augmentedJet ε) S (R S) hS.1 hr
  have hb := packet_bounds e b hS hε hf
  have hroom (s) (hs : s ∈ Icc 0 S) : s ∈ Inside e.q (R S) := by
    obtain ⟨hV,hE,hcorr⟩ := hb s hs
    exact inside_of_sizes e b hε hs hS.2 (hV.trans (by norm_num)) hcorr (hE.trans (by norm_num))
  obtain ⟨τ,hτ,hcl,hproj⟩ := e.classical_past hS.1.le (packet_compatible ε) hroom
  rw [packet_physical_datum] at hcl
  refine ⟨τ,physicalField e,hτ,hcl,?_,?_⟩
  · intro t ht
    obtain ⟨hV,hE,hsmall⟩ := hb t ht
    have he (x : ℝ) : ‖pfield e.q (t,x) - approxField ε (fun t ↦ b.profile t) t x‖ ≤ 1/2 := by
      rw [← error_eval e b ε]
      exact ((errorProfile e b ε t).norm_coe_le_norm x).trans hE
    constructor
    · have hm : ‖pfield e.q (t,0) - Resonance.approximate (b.profile t 0) 0 (t/ε) ε‖ ≤ 1/2 := by
        simpa only [approxField, zero_div] using he 0
      have H := PacketInitial.gradient_lower (Yfield e.q (t,0)) (deriv (physicalField e t) 0)
        (pfield e.q (t,0)) (b.profile t 0) hε.le (hproj t ht 0).symm
        (b.center t ht) (b.bound t ht 0) hsmall hm
      simpa only [Tracking.F, div_eq_mul_inv] using H
    · intro x
      have Hstate := PacketInitial.physical_state_bound (vProfile e t x)
        (((vProfile e t).norm_coe_le_norm x).trans hV)
      rw [← state_profile] at Hstate
      have Hp := p_bound e b hε ht hS.2 hsmall (hE.trans (by norm_num)) x
      have Hx := PacketInitial.gradient_upper_projected (Yfield e.q (t,x)) (deriv (physicalField e t) x)
        (pfield e.q (t,x)) (hproj t ht x).symm Hp
      refine ⟨Hstate, ?_, packet_support e hroom ht⟩
      simpa only [Tracking.F, div_eq_mul_inv] using Hx
  · intro t ht x
    refine ⟨Bounds.base.mulVec (vProfile e t x), ?_, ?_⟩
    · refine ⟨vProfile e t x, ?_, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        ((vProfile e t).norm_coe_le_norm x).trans (hb t ht).1
    · change Geometry.chart (Bounds.base.mulVec (vProfile e t x)) =
        Geometry.chart (Yfield e.q (t,x))
      rw [state_profile]

end MajdaLi.FinalConstruction
