import V10.IntegratingFactor
import MajdaLi.PacketInitial
import Mathlib.Topology.Order.Compact

/-! v10's running space-time suprema, weighted Grönwall, and first-exit bootstrap. -/
noncomputable section
open Set Filter MeasureTheory MajdaLi
open scoped Topology Interval
namespace V10.OriginalBootstrap
open MajdaLi.Tracking

/-- Exactly the running supremum on [0,t], as in v10 equation (84).
At nonnegative times the interval is nonempty. -/
def running (f : ℝ → ℝ) (t : ℝ) := sSup (f '' Icc 0 t)

theorem running_zero (f : ℝ → ℝ) : running f 0 = f 0 := by simp [running]

theorem le_running {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    {r s : ℝ} (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 r) : f s ≤ running f r :=
  (hf.mono (Icc_subset_Icc_right hr.2)).le_sSup_image_Icc hs

theorem running_le {t A : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 t, f s ≤ A) : running f t ≤ A := by
  refine csSup_le ⟨f 0,0,left_mem_Icc.mpr ht,rfl⟩ ?_
  rintro y ⟨s,hs,rfl⟩
  exact h s hs

/-- The actual running maximum is continuous for every continuous scalar norm
on a compact strip. Use the fixed index set [0,T] via min(t,x). -/
theorem running_continuousOn {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (running f) (Icc 0 T) := by
  let J := Icc (0:ℝ) T
  let g : J → J → ℝ := fun s t ↦ f (min (s:ℝ) (t:ℝ))
  have hc : Continuous g.uncurry := hf.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd))
    (fun p ↦ ⟨le_min p.1.property.1 p.2.property.1, (min_le_left _ _).trans p.1.property.2⟩)
  have hsup := (isCompact_univ : IsCompact (univ : Set J)).continuous_sSup (f := g) hc
  apply continuousOn_iff_continuous_restrict.mpr
  apply hsup.congr
  intro t
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨s,_,rfl⟩
    exact ⟨min (t:ℝ) (s:ℝ),⟨le_min t.property.1 s.property.1,min_le_left _ _⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨s,hs.1,hs.2.trans t.property.2⟩,trivial,?_⟩
    exact congrArg f (min_eq_right hs.2)

private theorem prefix_compare {t r : ℝ} (ht : t ∈ Icc 0 r) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 r)) (hg : ContinuousOn g (Icc 0 r))
    (hfg : ∀ s ∈ Icc 0 r, f s ≤ g s) (hgn : ∀ s ∈ Icc 0 r, 0 ≤ g s) :
    (∫ s in 0..t, f s) ≤ ∫ s in 0..r, g s := by
  have hs : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc_right ht.2
  apply (intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((hf.mono hs).intervalIntegrable_of_Icc ht.1) ((hg.mono hs).intervalIntegrable_of_Icc ht.1)
    (fun s h ↦ hfg s (hs h))).trans
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s h ↦ hgn s
      (Ioc_subset_Icc_self h))) (hg.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- Taking a running supremum in the characteristic inequalities. Each larger
nonnegative integrand and each extended time interval are justified separately. -/
theorem input_running {T ε : ℝ} {V E : ℝ → ℝ} (hT : T < 1) (hε : 0 ≤ ε)
    (hv : ContinuousOn V (Icc 0 T)) (he : ContinuousOn E (Icc 0 T))
    (hvn : ∀ s ∈ Icc 0 T, 0 ≤ V s) (hen : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hinput : ∀ s ∈ Icc 0 T, Input ε V E s) :
    ∀ t ∈ Icc 0 T, Input ε (running V) (running E) t := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hnF (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ F s := (F_pos ((hsub hs).2.trans_lt hT)).le
  have hvc := hv.mono hsub
  have hec := he.mono hsub
  have hvr := (running_continuousOn hv).mono hsub
  have her := (running_continuousOn he).mono hsub
  have hF := F_continuousOn (ht.2.trans_lt hT)
  have vmaj (s : ℝ) (hs : s ∈ Icc 0 t) : V s ≤ running V s :=
    le_running hv (hsub hs) (right_mem_Icc.mpr hs.1)
  have emaj (s : ℝ) (hs : s ∈ Icc 0 t) : E s ≤ running E s :=
    le_running he (hsub hs) (right_mem_Icc.mpr hs.1)
  constructor
  · apply running_le ht.1
    intro s hs
    have hh := prefix_compare hs (hF.mul hvc) (hF.mul hvr)
      (fun y hy ↦ mul_le_mul_of_nonneg_left (vmaj y hy) (hnF y hy))
      (fun y hy ↦ mul_nonneg (hnF y hy) ((hvn y (hsub hy)).trans (vmaj y hy)))
    exact (hinput s (hsub hs)).1.trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 326400)))
  · apply running_le ht.1
    intro s hs
    have h1 := prefix_compare hs (hF.mul hec) (hF.mul her)
      (fun y hy ↦ mul_le_mul_of_nonneg_left (emaj y hy) (hnF y hy))
      (fun y hy ↦ mul_nonneg (hnF y hy) ((hen y (hsub hy)).trans (emaj y hy)))
    have h2 := prefix_compare hs (hvc.mul (hF.pow 2)) (hvr.mul (hF.pow 2))
      (fun y hy ↦ mul_le_mul_of_nonneg_right (vmaj y hy) (sq_nonneg _))
      (fun y hy ↦ mul_nonneg ((hvn y (hsub hy)).trans (vmaj y hy)) (sq_nonneg _))
    have h3 := prefix_compare hs (hF.pow 3) (hF.pow 3) (fun _ _ ↦ le_rfl)
      (fun y hy ↦ pow_nonneg (hnF y hy) 3)
    apply (hinput s (hsub hs)).2.trans
    exact add_le_add (add_le_add (add_le_add (le_refl _)
       (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 672)))
       (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 96768)))
       (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0:ℝ)≤4800) hε))


/-- Strict improvement, including the two smallness conditions used before applying (10). -/
theorem improved_bounds {S T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, Input ε V E t) :
    ∀ t ∈ Icc 0 T, V t ≤ 3/40 ∧ E t ≤ 1/2 ∧ ε * F t ≤ 1 ∧ 80*ε*(F t)^2 ≤ 1/2 := by
  obtain ⟨hv, he⟩ := V10.IntegratingFactor.tracking_bounds hT₀ (hTS.trans_lt hS) hε hV hE hI
  intro t ht
  have hs : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans hTS⟩
  have ha := threshold_power hs hS hε hf (show 326400 ≤ 326402 by decide)
  have hN := threshold_power hs hS hε hf (show 326402 ≤ 326402 by decide)
  have h₁ := threshold_power hs hS hε hf (show 1 ≤ 326402 by decide)
  have h₂ := threshold_power hs hS hε hf (show 2 ≤ 326402 by decide)
  rw [pow_one] at h₁
  refine ⟨(hv _ ht).trans ?_, (he _ ht).trans ?_, h₁.trans (by norm_num), ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 16)).trans (by norm_num)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 1553184)).trans (by norm_num)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 80)).trans (by norm_num)

/-- If (10) is available at each endpoint whose strict bootstrap hypotheses hold at all
earlier times, there is no first exit on the truncated interval. -/
theorem no_first_exit {S T ε : ℝ} {V E : ℝ → ℝ} (_hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hderive : ∀ r ∈ Icc 0 T, (∀ s ∈ Ico 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r) :
    ∀ t ∈ Icc 0 T, V t < 3/20 ∧ E t < 1 := by
  let bad := (Icc 0 T ∩ V ⁻¹' Ici (3/20)) ∪ (Icc 0 T ∩ E ⁻¹' Ici 1)
  have hbclosed : IsClosed bad := (hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
    (hE.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hbsub : bad ⊆ Icc 0 T := union_subset inter_subset_left inter_subset_left
  have hc : IsCompact bad := isCompact_Icc.of_isClosed_subset hbclosed hbsub
  intro t ht
  by_contra hexit
  have hbad (r : ℝ) (hr : r ∈ Icc 0 T) (h : ¬ (V r < 3/20 ∧ E r < 1)) : r ∈ bad := by
    by_cases hv : V r < 3/20
    · exact Or.inr ⟨hr, le_of_not_gt (fun he ↦ h ⟨hv, he⟩)⟩
    · exact Or.inl ⟨hr, le_of_not_gt hv⟩
  have htbad : t ∈ bad := hbad t ht hexit
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn (f := id) ⟨t, htbad⟩ continuousOn_id
  have haT := hbsub ha
  have before : ∀ s ∈ Ico 0 a, V s < 3/20 ∧ E s < 1 := by
    intro s hs
    by_contra h
    have hsbad := hbad s ⟨hs.1, hs.2.le.trans haT.2⟩ h
    exact hs.2.not_ge (hmin hsbad)
  have hI : ∀ r ∈ Icc 0 a, Input ε V E r := fun r hr ↦
    hderive r ⟨hr.1, hr.2.trans haT.2⟩ (fun s hs ↦ before s ⟨hs.1, hs.2.trans_le hr.2⟩)
  have hs := V10.OriginalBootstrap.improved_bounds haT.1 (haT.2.trans hTS) hS hε hf
    (hV.mono (Icc_subset_Icc_right haT.2)) (hE.mono (Icc_subset_Icc_right haT.2))
    hI a ⟨haT.1, le_rfl⟩
  rcases ha with ha | ha
  · have hbadV : 3/20 ≤ V a := ha.2
    linarith only [hs.1, hbadV]
  · have hbadE : 1 ≤ E a := ha.2
    linarith only [hs.2.1, hbadE]

/-- Closedness of the set of endpoints satisfying both integral inequalities makes it possible
to derive them only while the bootstrap bounds are strict, and then pass to a first exit. -/
private theorem input_closed {T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hT : T < 1)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T)) :
    IsClosed {t | t ∈ Icc 0 T ∧ Input ε V E t} := by
  have prim (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (Icc 0 T) := by
    have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hT₀ hc
    simpa only [uIcc_of_le hT₀] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hF := F_continuousOn hT
  let vR := fun t ↦ 16*ε + 326400 * (∫ s in 0..t, F s * V s)
  let eR := fun t ↦ 96*ε + 672 * (∫ s in 0..t, F s * E s) +
    96768 * (∫ s in 0..t, V s * (F s)^2) + 4800*ε * (∫ s in 0..t, (F s)^3)
  have hvR : ContinuousOn vR (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (prim _ (hF.mul hV)))
  have heR : ContinuousOn eR (Icc 0 T) :=
    ((continuousOn_const.add (continuousOn_const.mul (prim _ (hF.mul hE)))).add
      (continuousOn_const.mul (prim _ (hV.mul (hF.pow 2))))).add
      (continuousOn_const.mul (prim _ (hF.pow 3)))
  have hvC := (hV.sub hvR).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  have heC := (hE.sub heR).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  convert hvC.inter heC using 1
  ext t
  change (t ∈ Icc 0 T ∧ V t ≤ vR t ∧ E t ≤ eR t) ↔
    (t ∈ Icc 0 T ∧ V t - vR t ≤ 0) ∧ (t ∈ Icc 0 T ∧ E t - eR t ≤ 0)
  simp only [sub_nonpos]
  tauto

/-- Endpoint-safe bootstrap: the characteristic inequalities are assumed only on strictly
admissible closed strips. All the quantitative conclusions then hold on the whole strip. -/
theorem closed_bootstrap {S T ε : ℝ} {V E : ℝ → ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1)
    (hε : 0 ≤ ε) (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hinit : V 0 < 3/20 ∧ E 0 < 1)
    (hderive : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r) :
    ∀ t ∈ Icc 0 T, V t ≤ 16*ε*(F t)^326400 ∧ E t ≤ 1553184*ε*(F t)^326402 ∧
      V t ≤ 3/40 ∧ E t ≤ 1/2 ∧ ε * F t ≤ 1 ∧ 80*ε*(F t)^2 ≤ 1/2 := by
  have hc := input_closed (ε := ε) hT₀ (hTS.trans_lt hS) hV hE
  have hext : ∀ r ∈ Icc 0 T, (∀ s ∈ Ico 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r := by
    intro r hr hprefix
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact hderive 0 hr (fun s hs ↦ (le_antisymm hs.2 hs.1) ▸ hinit)
    · have hinc : Ico 0 r ⊆ {t | t ∈ Icc 0 T ∧ Input ε V E t} := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hr.2⟩
        exact ⟨hsT, hderive s hsT (fun v hv ↦ hprefix v ⟨hv.1, hv.2.trans_lt hs.2⟩)⟩
      have hend : r ∈ closure (Ico 0 r) := by
        rw [closure_Ico h.ne]
        exact right_mem_Icc.2 h.le
      exact (closure_minimal hinc hc hend).2
  have hstrict := V10.OriginalBootstrap.no_first_exit hT₀ hTS hS hε hf hV hE hext
  have hI : ∀ r ∈ Icc 0 T, Input ε V E r := fun r hr ↦
    hderive r hr (fun s hs ↦ hstrict s ⟨hs.1, hs.2.trans hr.2⟩)
  have htrack := V10.IntegratingFactor.tracking_bounds hT₀ (hTS.trans_lt hS) hε hV hE hI
  exact fun t ht ↦ ⟨htrack.1 t ht, htrack.2 t ht, V10.OriginalBootstrap.improved_bounds hT₀ hTS hS hε hf hV hE hI t ht⟩



/-- The bootstrap hypotheses are on all earlier times. We apply the numerical
inequalities to the paper's running V,E themselves, after deriving those from
the instantaneous characteristic estimates. -/
theorem closed_bootstrap_running {S T ε : ℝ} {V E : ℝ → ℝ}
    (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1) (hε : 0 ≤ ε)
    (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (hV : ContinuousOn V (Icc 0 T)) (hE : ContinuousOn E (Icc 0 T))
    (hvn : ∀ s ∈ Icc 0 T, 0 ≤ V s) (hen : ∀ s ∈ Icc 0 T, 0 ≤ E s)
    (hinit : V 0 < 3/20 ∧ E 0 < 1)
    (hderive : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, V s < 3/20 ∧ E s < 1) → Input ε V E r) :
    ∀ t ∈ Icc 0 T, running V t ≤ 16*ε*(F t)^326400 ∧ running E t ≤ 1553184*ε*(F t)^326402 ∧
      running V t ≤ 3/40 ∧ running E t ≤ 1/2 ∧ ε*F t ≤ 1 ∧ 80*ε*(F t)^2 ≤ 1/2 := by
  apply V10.OriginalBootstrap.closed_bootstrap hT₀ hTS hS hε hf (running_continuousOn hV)
    (running_continuousOn hE) (by simpa only [running_zero] using hinit)
  intro r hr hrs
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  have hi : ∀ u ∈ Icc 0 r, Input ε V E u := by
    intro u hu
    apply hderive u (hsub hu)
    intro s hs
    have hs' : s ∈ Icc 0 r := ⟨hs.1,hs.2.trans hu.2⟩
    exact ⟨(le_running hV (hsub hs') (right_mem_Icc.mpr hs.1)).trans_lt (hrs s hs').1,
      (le_running hE (hsub hs') (right_mem_Icc.mpr hs.1)).trans_lt (hrs s hs').2⟩
  exact input_running ((hr.2.trans hTS).trans_lt hS) hε (hV.mono hsub) (hE.mono hsub)
    (fun s hs ↦ hvn s (hsub hs)) (fun s hs ↦ hen s (hsub hs)) hi r (right_mem_Icc.mpr hr.1)

open MajdaLi.PacketInitial MajdaLi.CharacteristicEstimates

/-- Estimates along the whole available packet: equations and compatibility need to be
established only on the earlier strips satisfying the strict bootstrap inequalities. -/
theorem packet_tracking_running {S T ε : ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3)
    (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hvinit : ∀ x, v 0 x = v₀ ε x) (hpinit : ∀ x, p (0,x) = p₀ ε x)
    (hbinit : ∀ x, b 0 x = b₀ x)
    (hstate : ∀ r ∈ Icc 0 T, ∀ x, Y (r,x) = Bounds.base.mulVec (v r x))
    (heq : ∀ r ∈ Icc 0 T, ∀ x, e r x = p (r,x) - approxField ε b r x)
    (henv : ∀ i x₀ s, s ∈ Ioo 0 T → EnvelopeAt b i s x₀)
    (hY : ∀ s ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ Y (s,x))
    (hp : ∀ s ∈ Ioo 0 T, ∀ x i, DifferentiableAt ℝ (fun z ↦ p z i) (s,x))
    (hevol : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, size v s < 3/20 ∧ size e s < 1) →
      ∀ s ∈ Ioo 0 r, ∀ x, Compatibility.TimeEquation Y p (s,x) ∧
        Compatibility.GradientEquation Y p (s,x) ∧ p (s,x) = Compatibility.actualGradient Y (s,x)) :
    ∀ s ∈ Icc 0 T, running (size v) s ≤ 16*ε*(Tracking.F s)^326400 ∧
      running (size e) s ≤ 1553184*ε*(Tracking.F s)^326402 ∧
      running (size v) s ≤ 3/40 ∧ running (size e) s ≤ 1/2 ∧ ε*Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
  have hstart := initial_sizes hε v e hvinit (fun x ↦ by
    rw [heq 0 ⟨le_rfl, hT₀⟩ x, hpinit, approxField, hbinit, zero_div])
  have hz := Tracking.threshold_power (t := 0) (show 0 ∈ Icc 0 S from ⟨le_rfl, hT₀.trans hTS⟩)
    hS hε.le hf (n := 0) (by decide)
  simp only [pow_zero, mul_one] at hz
  apply V10.OriginalBootstrap.closed_bootstrap_running hT₀ hTS hS hε.le hf (size_continuousOn hv) (size_continuousOn he)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    ⟨by linarith only [hstart.1, hz], by linarith only [hstart.2, hz]⟩
  intro r hr hstrict
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  have hsub' : Ioo 0 r ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le hr.2⟩
  have hsmall (s : ℝ) (hs : s ∈ Ioo 0 r) :
      ε * Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
    have hsS : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le.trans (hr.2.trans hTS)⟩
    have h₁ := Tracking.threshold_power hsS hS hε.le hf (show 1 ≤ 326402 by decide)
    have h₂ := Tracking.threshold_power hsS hS hε.le hf (show 2 ≤ 326402 by decide)
    rw [pow_one] at h₁
    exact ⟨h₁.trans (by norm_num), by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 80)).trans (by norm_num)⟩
  have hm := hevol r hr hstrict
  exact input_of_compatible_packet hr.1 (hr.2.trans_lt (hTS.trans_lt hS)) hε Y p v e b
    (hv.mono hsub) (he.mono hsub) hstart.1 hstart.2
    (fun s hs ↦ hstate s (hsub hs)) (fun s hs ↦ heq s (hsub hs)) hsmall
    (fun s hs ↦ (hstrict s ⟨hs.1.le, hs.2.le⟩).2) (fun i x₀ s hs ↦ henv i x₀ s (hsub' hs))
    (fun s hs ↦ hY s (hsub' hs)) (fun s hs ↦ hp s (hsub' hs))
    (fun s hs x ↦ (hm s hs x).1) (fun s hs x ↦ (hm s hs x).2.1) (fun s hs x ↦ (hm s hs x).2.2)


theorem packet_tracking {S T ε : ℝ} (hT₀ : 0 ≤ T) (hTS : T ≤ S) (hS : S < 1) (hε : 0 < ε)
    (hf : ε ≤ (1/3106368 : ℝ) * (1-S)^326402)
    (Y p : Compatibility.SF) (v e : Profiles) (b : Field 3)
    (hv : ContinuousOn v (Icc 0 T)) (he : ContinuousOn e (Icc 0 T))
    (hvinit : ∀ x, v 0 x = v₀ ε x) (hpinit : ∀ x, p (0,x) = p₀ ε x)
    (hbinit : ∀ x, b 0 x = b₀ x)
    (hstate : ∀ r ∈ Icc 0 T, ∀ x, Y (r,x) = Bounds.base.mulVec (v r x))
    (heq : ∀ r ∈ Icc 0 T, ∀ x, e r x = p (r,x) - approxField ε b r x)
    (henv : ∀ i x₀ s, s ∈ Ioo 0 T → EnvelopeAt b i s x₀)
    (hY : ∀ s ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ Y (s,x))
    (hp : ∀ s ∈ Ioo 0 T, ∀ x i, DifferentiableAt ℝ (fun z ↦ p z i) (s,x))
    (hevol : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, size v s < 3/20 ∧ size e s < 1) →
      ∀ s ∈ Ioo 0 r, ∀ x, Compatibility.TimeEquation Y p (s,x) ∧
        Compatibility.GradientEquation Y p (s,x) ∧ p (s,x) = Compatibility.actualGradient Y (s,x)) :
    ∀ s ∈ Icc 0 T, size v s ≤ 16*ε*(Tracking.F s)^326400 ∧
      size e s ≤ 1553184*ε*(Tracking.F s)^326402 ∧
      size v s ≤ 3/40 ∧ size e s ≤ 1/2 ∧ ε*Tracking.F s ≤ 1 ∧ 80*ε*(Tracking.F s)^2 ≤ 1/2 := by
  have hr := packet_tracking_running hT₀ hTS hS hε hf Y p v e b hv he hvinit hpinit hbinit
    hstate heq henv hY hp hevol
  intro s hs
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hr s hs
  have hv' := le_running (size_continuousOn hv) hs (right_mem_Icc.mpr hs.1)
  have he' := le_running (size_continuousOn he) hs (right_mem_Icc.mpr hs.1)
  exact ⟨hv'.trans h1,he'.trans h2,hv'.trans h3,he'.trans h4,h5,h6⟩

end V10.OriginalBootstrap
