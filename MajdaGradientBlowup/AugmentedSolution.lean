import MajdaGradientBlowup.Drivers
import MajdaGradientBlowup.Unshift
import MajdaGradientBlowup.SupProfiles
import MajdaGradientBlowup.CoefficientBounds

/-! The six concrete transport equations, the cutoff evolution, and physical reconstruction. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
open MajdaGradientBlowup.Transport MajdaGradientBlowup.Compatibility

namespace MajdaGradientBlowup.Drivers

def Yfield (q : TX → State 6) := Ypart ∘ q
def pfield (q : TX → State 6) := ppart ∘ q

private theorem d_project {m} (v : TX) {f : TX → State m} {z : TX}
    (h : DifferentiableAt ℝ f z) (i : Fin m) :
    d v (fun z ↦ f z i) z = d v f z i := by
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp z
    h.hasFDerivAt
  exact congrArg (fun L : TX →L[ℝ] ℝ ↦ L v) he.fderiv

theorem yfield_C1 {O : Set TX} {q : TX → State 6} (hq : ContDiffOn ℝ 1 q O) :
    ContDiffOn ℝ 1 (Yfield q) O := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffOn_pi.mp hq) 0
  · exact (contDiffOn_pi.mp hq) 1
  · exact (contDiffOn_pi.mp hq) 2

theorem pfield_C1 {O : Set TX} {q : TX → State 6} (hq : ContDiffOn ℝ 1 q O) :
    ContDiffOn ℝ 1 (pfield q) O := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffOn_pi.mp hq) 3
  · exact (contDiffOn_pi.mp hq) 4
  · exact (contDiffOn_pi.mp hq) 5

/-- At every point where the cutoff is one, the six scalar transport laws are the two
actual PDEs in chart coordinates. -/
theorem equations_when_uncut {q : TX → State 6} {z : TX} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableAt ℝ (Yfield q) z) (hbound : ‖q z‖ ≤ r)
    (heq : ∀ j, d (1, familySpeed j) (fun z ↦ q z j) z = cutSource augmented r hr (q z) j) :
    TimeEquation (Yfield q) (pfield q) z ∧ GradientEquation (Yfield q) (pfield q) z := by
  have he (j) := (heq j).trans (congrFun (cutSource_agrees augmented r hr hbound) j)
  constructor
  · unfold TimeEquation
    ext i
    unfold dt
    rw [← d_project (1,0) hd i]
    fin_cases i
    · exact he 0
    · exact he 1
    · exact he 2
  · intro i
    fin_cases i
    · exact he 3
    · exact he 4
    · exact he 5

private theorem space_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TX → E} {t x : ℝ} (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun y ↦ f (t,y)) (dx f (t,x)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private theorem time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TX → E} {t x : ℝ} (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s ↦ f (s,x)) (dt f (t,x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Mixed derivatives of any C² scalar observation of the physical chart coordinates.
Requires only joint C¹ of Y and the three first-derivative graph profiles, not Y_xx. -/
theorem mixedAt_smooth_observation {O : Set TX} (ho : IsOpen O) {Y : SF}
    (hY : DifferentiableOn ℝ Y O) {t x : ℝ} (hz : (t,x) ∈ O)
    (hcoords : ∀ i, MixedAt (fun z ↦ Y z i) (t,x)) {g : V → ℝ} (hg : ContDiff ℝ 2 g) :
    MixedAt (g ∘ Y) (t,x) := by
  let z : TX := (t,x)
  let M : V := fun i ↦ deriv (fun y ↦ dt (fun z ↦ Y z i) (t,y)) x
  have hdiff {w} (hw : w ∈ O) := (hY w hw).differentiableAt (ho.mem_nhds hw)
  have nhx : ∀ᶠ y in 𝓝 x, (t,y) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto (ho.mem_nhds hz)
  have nht : ∀ᶠ s in 𝓝 t, (s,x) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto (ho.mem_nhds hz)
  have hTx : HasDerivAt (fun y ↦ dt Y (t,y)) M x := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hcoords i).1.hasDerivAt.congr_of_eventuallyEq
      (nhx.mono fun _ hw ↦ (d_project (1,0) (hdiff hw) i).symm)
  have hXt : HasDerivWithinAt (fun s ↦ dx Y (s,x)) M (Ici t) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have he : (fun s ↦ dx Y (s,x) i) =ᶠ[𝓝 t] fun s ↦ dx (fun z ↦ Y z i) (s,x) :=
      nht.mono fun _ hw ↦ (d_project (0,1) (hdiff hw) i).symm
    exact (hcoords i).2.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds
  have hdir (v : TX) {w} (hw : w ∈ O) :
      d v (g ∘ Y) w = fderiv ℝ g (Y w) (d v Y w) := by
    unfold d
    rw [fderiv_comp w (hg.differentiable (by norm_num) _) (hdiff hw), ContinuousLinearMap.comp_apply]
  have hgg := ((hg.contDiffAt (x := Y z)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgx := hgg.hasFDerivAt.comp_hasDerivAt x (space_slice (hdiff hz))
  have hgt := hgg.hasFDerivAt.comp_hasDerivAt t (time_slice (hdiff hz))
  have hobsx : (fun y ↦ dt (g ∘ Y) (t,y)) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ g (Y (t,y)) (dt Y (t,y))) := nhx.mono fun _ hw ↦ hdir (1,0) hw
  have hobst : (fun s ↦ dx (g ∘ Y) (s,x)) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ g (Y (s,x)) (dx Y (s,x))) := nht.mono fun _ hw ↦ hdir (0,1) hw
  have Hx := (hgx.clm_apply hTx).congr_of_eventuallyEq hobsx
  have Ht := (hgt.hasDerivWithinAt.clm_apply hXt).congr_of_eventuallyEq
    (hobst.filter_mono nhdsWithin_le_nhds) hobst.self_of_nhds
  refine ⟨Hx.differentiableAt, ?_⟩
  change HasDerivWithinAt (fun s ↦ dx (g ∘ Y) (s,x)) (deriv (fun y ↦ dt (g ∘ Y) (t,y)) x) (Ici t) t
  rw [Hx.deriv]
  have sym := (hg.contDiffAt (x := Y z)).isSymmSndFDerivAt (by norm_num) (dx Y z) (dt Y z)
  change HasDerivWithinAt (fun s : ℝ ↦ dx (g ∘ Y) (s,x))
    (fderiv ℝ (fderiv ℝ g) (Y z) (dx Y z) (dt Y z) + fderiv ℝ g (Y z) M) (Ici t) t
  rw [sym]
  exact Ht

/-- When the cutoff is inactive on the open domain, compatibility of the initial gradient
recovers the physical conservation law on the specified vertical segment. Only the chart
coordinates Y, which actually have zero transport speeds, are assumed to be graph profiles. -/
theorem compatible_from_six {O : Set TX} (ho : IsOpen O) {q : TX → State 6} {r : ℝ} (hr : 0 < r)
    (hq : ContDiffOn ℝ 1 q O) (hbound : ∀ z ∈ O, ‖q z‖ ≤ r)
    (heq : ∀ z ∈ O, ∀ j, d (1,familySpeed j) (fun z ↦ q z j) z = cutSource augmented r hr (q z) j)
    (a b x : ℝ) (hx : ∀ s ∈ Icc a b, (s,x) ∈ O)
    (hinit : actualGradient (Yfield q) (a,x) = pfield q (a,x))
    (hprof : ∀ s ∈ Ico a b, ∀ i : Fin 3, ProfileAt (fun z ↦ Yfield q z i) (s,x)) :
    ∀ s ∈ Icc a b, defect (Yfield q) (pfield q) (s,x) = 0 ∧ PhysicalEquation (Yfield q) (s,x) := by
  have hY := yfield_C1 hq
  have hp := (pfield_C1 hq).differentiableOn one_ne_zero
  have hreal (z) (hz : z ∈ O) := equations_when_uncut hr
    (((hY z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero) (hbound z hz) (heq z hz)
  apply compatible_on_segment_C1 ho hY hp (fun z hz ↦ (hreal z hz).1) (fun z hz ↦ (hreal z hz).2)
    a b x hx hinit
  intro s hmem
  have hz := hx s (mem_Icc_of_Ico hmem)
  have hmix (i : Fin 3) : MixedAt (fun z ↦ Yfield q z i) (s,x) := by
    obtain ⟨u,v,hrep,hv⟩ := hprof s hmem i
    simp only [evalValue_apply] at hrep
    exact mixedAt_of_profile ho (((contDiffOn_pi.mp hY) i).differentiableOn one_ne_zero) u hrep s x hz v hv
  refine ⟨hmix 1, fun i ↦ ?_⟩
  have hg : ContDiff ℝ 2 (fun Y : V ↦ wCLM i (Geometry.chart Y)) :=
    (wCLM i).contDiff.comp (Geometry.chart_analytic.of_le (by simp))
  exact mixedAt_smooth_observation ho (hY.differentiableOn one_ne_zero) hz hmix hg

def Inside {m} (q : TX → State m) (r : ℝ) :=
  {t : ℝ | ∃ C : ℝ, C < r ∧ ∀ x, ‖q (t,x)‖ ≤ C}

private theorem open_inside_unshift {m} (c : State m) {v : ℝ → JetSpace m}
    {I : Set ℝ} (ho : IsOpen I) (hc : ContinuousOn v I) (r : ℝ) :
    IsOpen (I ∩ Inside (unshift c v) r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨C,hC,hbound⟩ := ht.2
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  let ε := (r-C)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hn : ∀ᶠ s in 𝓝 t, dist (v s) (v t) < ε :=
    (hc t ht.1).continuousAt (ho.mem_nhds ht.1) |>.tendsto |>.eventually
      (Metric.ball_mem_nhds (v t) hε)
  filter_upwards [ho.mem_nhds ht.1, hn] with s hs hnear
  refine ⟨hs, C+ε, by dsimp [ε]; linarith, fun x ↦ ?_⟩
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hC₀ hε.le)).2
  intro i
  let y := x-c i*s
  have hval : (v t i).val.1 y = unshift c v (t,y+c i*t) i := by simp [unshift, evaluate]
  have hprev : ‖(v t i).val.1 y‖ ≤ C := by
    rw [hval]
    exact (norm_le_pi_norm _ i).trans (hbound _)
  have hdist : dist ((v s i).val.1 y) ((v t i).val.1 y) ≤ dist (v s) (v t) :=
    (BoundedContinuousFunction.dist_coe_le_dist (f := (v s i).val.1.toBCF)
      (g := (v t i).val.1.toBCF) y).trans ((show dist (v s i).val.1 (v t i).val.1 ≤
        dist (v s i) (v t i) from le_max_left _ _).trans (dist_le_pi_dist (v s) (v t) i))
  change ‖(v s i).val.1 y‖ ≤ _
  calc _ ≤ dist ((v s i).val.1 y) ((v t i).val.1 y) + ‖(v t i).val.1 y‖ := by
             simpa only [dist_zero_right] using dist_triangle ((v s i).val.1 y) ((v t i).val.1 y) 0
       _ ≤ C+ε := by linarith

/-- All properties of the finite-window solution of the *cutoff* six-component problem.
The original, uncut transport and the physical law are recovered only where the radius bound holds. -/
structure CutEvolution (v₀ : JetSpace 6) (S r : ℝ) (hr : 0 < r) where
  left : ℝ
  right : ℝ
  left_neg : left < 0
  beyond : S < right
  q : TX → State 6
  initial : ∀ x i, q (0,x) i = (v₀ i).val.1 x
  smooth : ContDiffOn ℝ 1 q (Ioo left right ×ˢ univ)
  equation : ∀ t ∈ Ioo left right, ∀ x i, d (1,familySpeed i) (fun z ↦ q z i) (t,x) =
    cutSource augmented r hr (q (t,x)) i
  stationary : ∀ t ∈ Ioo left right, ∀ x i, ProfileAt (fun z ↦ Yfield q z i) (t,x)
  inside_open : IsOpen (Ioo left right ∩ Inside q r)
  supProfile : ℝ → ℝ →ᵇ State 6
  sup_eq : ∀ t x, supProfile t x = q (t,x)
  sup_continuous : ContinuousOn supProfile (Ioo left right)

private theorem within_of_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E}
    {v' : E} {t : ℝ} (h : HasDerivAt v v' t) (I : Set ℝ) : HasDerivWithinAt v v' I t :=
  h.hasDerivWithinAt

theorem cutEvolution_of_comoving (v₀ : JetSpace 6) (S r : ℝ) (hS : 0 < S) (hr : 0 < r)
    (hf : ContDiff ℝ 2 (cutSource augmented r hr)) (h0 : cutSource augmented r hr 0 = 0)
    {a : ℝ} (ha : a < 0) (v : ℝ → JetSpace 6) (hv0 : v 0 = v₀)
    (hv : ∀ t ∈ Ioo a (S+1), HasDerivAt v (jetRhs familySpeed (cutSource augmented r hr)
      hf h0 t (v t)) t) : Nonempty (CutEvolution v₀ S r hr) := by
  let left := a/2
  let right := S+1/2
  have hl : left < 0 := by dsimp [left]; linarith
  have hR : S < right := by dsimp [right]; linarith
  have hlr : left < right := lt_trans hl (lt_trans hS hR)
  have hI : Icc left right ⊆ Ioo a (S+1) := by
    intro t h
    exact ⟨lt_of_lt_of_le (by dsimp [left]; linarith) h.1,
      lt_of_le_of_lt h.2 (by dsimp [right]; linarith)⟩
  have hh t (ht : t ∈ Icc left right) : HasDerivWithinAt v
      (jetRhs familySpeed (cutSource augmented r hr) hf h0 t (v t)) (Icc left right) t :=
    within_of_at (E := JetSpace 6) (v := v) (hv t (hI ht)) _
  let q := unshift familySpeed v
  have hs := unshift_C1 familySpeed (jetCurve_C1 familySpeed hf h0 hlr v hh)
  refine ⟨⟨left,right,hl,hR,q,?_,hs.mono ?_,?_,?_,?_,unshiftBCF familySpeed v,
    unshiftBCF_apply familySpeed v,?_⟩⟩
  · intro x i
    simp [q, unshift, evaluate, hv0]
  · exact prod_mono Ioo_subset_Icc_self (Subset.refl _)
  · intro t ht x i
    exact unshift_interior_equation familySpeed hf h0 v hh ht x i
  · intro t ht x i
    have hj (j : Fin 6) (hj0 : familySpeed j = 0) :
        ProfileAt (fun z ↦ q z j) (t,x) :=
      profileAt_zero_speed familySpeed j hj0 (show t ∈ Ico left right from ⟨ht.1.le, ht.2⟩) x
        (hh t (Ioo_subset_Icc_self ht))
    fin_cases i
    · exact hj 0 rfl
    · exact hj 1 rfl
    · exact hj 2 rfl
  · have hc := (jetCurve_C1 familySpeed hf h0 hlr v hh).continuousOn.mono Ioo_subset_Icc_self
    exact open_inside_unshift familySpeed isOpen_Ioo hc r
  · exact unshiftBCF_continuousOn _ ((jetCurve_C1 familySpeed hf h0 hlr v hh).continuousOn.mono
      Ioo_subset_Icc_self)

/-- Unconditional existence for the concrete radius-cutoff Majda–Li augmentation on an open
time interval strictly containing the requested finite window. -/
theorem exists_cutEvolution (v₀ : JetSpace 6) (S r : ℝ) (hS : 0 < S) (hr : 0 < r) :
    Nonempty (CutEvolution v₀ S r hr) := by
  have hf : ContDiff ℝ 2 augmented := augmented_smooth.of_le (by simp)
  obtain ⟨a,ha,v,hv0,hv⟩ := cutSource_open_evolution familySpeed hf augmented_zero r hr v₀ S hS
  exact cutEvolution_of_comoving v₀ S r hS hr _ _ ha v hv0 hv

theorem CutEvolution.recover {v₀ : JetSpace 6} {S r : ℝ} {hr : 0 < r}
    (e : CutEvolution v₀ S r hr) {O : Set TX} (ho : IsOpen O)
    (hO : O ⊆ Ioo e.left e.right ×ˢ univ) (hb : ∀ z ∈ O, ‖e.q z‖ ≤ r)
    (a b x : ℝ) (hx : ∀ s ∈ Icc a b, (s,x) ∈ O)
    (hinit : actualGradient (Yfield e.q) (a,x) = pfield e.q (a,x)) :
    ∀ s ∈ Icc a b, defect (Yfield e.q) (pfield e.q) (s,x) = 0 ∧ PhysicalEquation (Yfield e.q) (s,x) := by
  exact compatible_from_six ho hr (e.smooth.mono hO) hb (fun z hz ↦ e.equation z.1 (hO hz).1 z.2)
    a b x hx hinit (fun s hs ↦ e.stationary s (hO (hx s (mem_Icc_of_Ico hs))).1 x)

def CompatibleData (v₀ : JetSpace 6) : Prop :=
  ∀ x, (Geometry.coeff (Ypart (sample v₀ x).1)).Lhat.mulVec (Ypart (sample v₀ x).2) =
    ppart (sample v₀ x).1

/-- The compatibility required by the PDE is verified directly at the prescribed initial
profile and its certified spatial derivative, before the transport is evolved. -/
theorem CutEvolution.initial_compatible {v₀ : JetSpace 6} {S r : ℝ} {hr : 0 < r}
    (e : CutEvolution v₀ S r hr) (hS : 0 ≤ S) (hinit : CompatibleData v₀) (x : ℝ) :
    actualGradient (Yfield e.q) (0,x) = pfield e.q (0,x) := by
  have hO : IsOpen (Ioo e.left e.right ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hz : ((0,x) : TX) ∈ Ioo e.left e.right ×ˢ (univ : Set ℝ) :=
    ⟨⟨e.left_neg, lt_of_le_of_lt hS e.beyond⟩, trivial⟩
  have hY := yfield_C1 e.smooth
  have hd := ((hY _ hz).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hval (y : ℝ) : e.q (0,y) = (sample v₀ y).1 := funext (e.initial y)
  have he : (fun y ↦ Yfield e.q (0,y)) = fun y ↦ Ypart (sample v₀ y).1 :=
    funext fun y ↦ congrArg Ypart (hval y)
  have hcurve : HasDerivAt (fun y ↦ Ypart (sample v₀ y).1) (Ypart (sample v₀ x).2) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (v₀ 0).property x
    · exact (v₀ 1).property x
    · exact (v₀ 2).property x
  have hx : dx (Yfield e.q) (0,x) = Ypart (sample v₀ x).2 := by
    rw [← (space_slice hd).deriv, he, hcurve.deriv]
  unfold actualGradient
  rw [hx]
  change (Geometry.coeff (Ypart (e.q (0,x)))).Lhat.mulVec _ = ppart (e.q (0,x))
  rw [hval]
  exact hinit x

theorem CutEvolution.recover_from_zero {v₀ : JetSpace 6} {S r : ℝ} {hr : 0 < r}
    (e : CutEvolution v₀ S r hr) (hS : 0 ≤ S) (hinit : CompatibleData v₀) {O : Set TX}
    (ho : IsOpen O) (hO : O ⊆ Ioo e.left e.right ×ˢ univ) (hb : ∀ z ∈ O, ‖e.q z‖ ≤ r)
    (b x : ℝ) (hx : ∀ s ∈ Icc 0 b, (s,x) ∈ O) : ∀ s ∈ Icc 0 b,
      defect (Yfield e.q) (pfield e.q) (s,x) = 0 ∧ PhysicalEquation (Yfield e.q) (s,x) :=
  e.recover ho hO hb 0 b x hx (e.initial_compatible hS hinit x)

/-- Uniform room below the cutoff on [0,S] supplies a classical solution until some τ>S.
The projected characteristic derivative is exactly the one of the physical state. -/
theorem CutEvolution.extend_past {v₀ : JetSpace 6} {S r : ℝ} {hr : 0 < r}
    (e : CutEvolution v₀ S r hr) (hS : 0 ≤ S) (hinit : CompatibleData v₀)
    (hroom : ∀ s ∈ Icc 0 S, s ∈ Inside e.q r) :
    ∃ τ : ℝ, S < τ ∧ τ < e.right ∧ (∀ t ∈ Icc 0 τ, t ∈ Inside e.q r) ∧ ∀ t ∈ Icc 0 τ, ∀ x,
      (Geometry.coeff (Yfield e.q (t,x))).L.mulVec
        (deriv (fun y ↦ Geometry.chart (Yfield e.q (t,y))) x) = pfield e.q (t,x) ∧
      HasDerivAt (fun s ↦ Geometry.chart (Yfield e.q (s,x)))
        (-deriv (fun y ↦ MajdaGradientBlowup.flux (Geometry.chart (Yfield e.q (t,y)))) x) t := by
  let I := Ioo e.left e.right ∩ Inside e.q r
  have hwin (s) (hs : s ∈ Icc 0 S) : s ∈ I :=
    ⟨⟨lt_of_lt_of_le e.left_neg hs.1, lt_of_le_of_lt hs.2 e.beyond⟩, hroom s hs⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp e.inside_open S (hwin S ⟨hS, le_rfl⟩)
  let τ := S+ε/2
  have htau : S < τ := by dsimp [τ]; linarith
  have hfull {s} (hs : s ∈ Icc 0 τ) : s ∈ I := by
    by_cases h : s ≤ S
    · exact hwin s ⟨hs.1,h⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by linarith))]
      have hb := hs.2
      dsimp [τ] at hb
      linarith
  have hm : I ×ˢ (univ : Set ℝ) ⊆ Ioo e.left e.right ×ˢ univ :=
    fun _ hz ↦ ⟨hz.1.1,hz.2⟩
  have ho : IsOpen (I ×ˢ (univ : Set ℝ)) := e.inside_open.prod isOpen_univ
  have hb (z) (hz : z ∈ I ×ˢ (univ : Set ℝ)) : ‖e.q z‖ ≤ r := by
    obtain ⟨C,hC,hx⟩ := hz.1.2
    exact (hx z.2).trans hC.le
  refine ⟨τ,htau,(hfull (show τ ∈ Icc 0 τ from ⟨hS.trans htau.le, le_rfl⟩)).1.2,
    fun t ht ↦ (hfull ht).2,?_⟩
  intro t ht x
  have hseg : ∀ s ∈ Icc 0 τ, (s,x) ∈ I ×ˢ (univ : Set ℝ) := fun s hs ↦ ⟨hfull hs,trivial⟩
  obtain ⟨hq,hp⟩ := e.recover_from_zero hS hinit ho hm hb τ x hseg t ht
  have hz := hm (hseg t ht)
  have hvalid := (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
  have hd := (((yfield_C1 e.smooth) _ hz).contDiffAt hvalid).differentiableAt one_ne_zero
  have hU := (Geometry.chart_analytic.differentiable (by simp) _).comp (t,x) hd
  have hF := (Geometry.analyticFlux_statement.differentiable (by simp) _).comp (t,x) hU
  have hspace := (space_slice hU).deriv
  simp only [Function.comp_apply] at hspace
  constructor
  · rw [hspace, projected_physical_gradient hd]
    exact sub_eq_zero.mp hq
  · have he := eq_neg_of_add_eq_zero_left hp
    have hfspace := (space_slice hF).deriv
    simp only [Function.comp_apply] at hfspace
    rw [hfspace, ← he]
    exact time_slice hU

def physicalField {v₀ S r hr} (e : CutEvolution v₀ S r hr) : Field 3 :=
  fun t x ↦ Geometry.chart (Yfield e.q (t,x))

def physicalDatum (v₀ : JetSpace 6) : ℝ → V := fun x ↦ Geometry.chart (Ypart (sample v₀ x).1)

/-- Inactive cutoff on the tracked interval gives an actual classical solution through a
strictly later time, including the uniform derivative requirement of MajdaGradientBlowup.Classical. -/
theorem CutEvolution.classical_past {v₀ : JetSpace 6} {S r : ℝ} {hr : 0 < r}
    (e : CutEvolution v₀ S r hr) (hS : 0 ≤ S) (hinit : CompatibleData v₀)
    (hroom : ∀ s ∈ Icc 0 S, s ∈ Inside e.q r) :
    ∃ τ : ℝ, S < τ ∧ MajdaGradientBlowup.Classical univ MajdaGradientBlowup.flux (fun _ ↦ 0) (physicalDatum v₀)
      (physicalField e) τ ∧ ∀ t ∈ Icc 0 S, ∀ x,
        (Geometry.coeff (Yfield e.q (t,x))).L.mulVec (deriv (physicalField e t) x) = pfield e.q (t,x) := by
  obtain ⟨τ,hτ,hright,hinside,hreal⟩ := e.extend_past hS hinit hroom
  have ho : Ico (0 : ℝ) τ ×ˢ (univ : Set ℝ) ⊆ Ioo e.left e.right ×ˢ univ :=
    fun _ h ↦ ⟨⟨lt_of_lt_of_le e.left_neg h.1.1, lt_trans h.1.2 hright⟩, h.2⟩
  have hb {t} (ht : t ∈ Icc 0 τ) (x : ℝ) : ‖e.q (t,x)‖ ≤ r := by
    obtain ⟨C,hC,hx⟩ := hinside t ht
    exact (hx x).trans hC.le
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : State 6) r).exists_bound_of_continuousOn
    (Geometry.chart_analytic.continuous.comp Ypart_smooth.continuous).continuousOn
  refine ⟨τ,hτ,⟨(Geometry.chart_analytic.of_le (by simp)).comp_contDiffOn
      ((yfield_C1 e.smooth).mono ho), ?_, ?_, ?_⟩, ?_⟩
  · intro x
    change Geometry.chart (Ypart (e.q (0,x))) = _
    rw [show e.q (0,x) = (sample v₀ x).1 from funext (e.initial x)]
    rfl
  · intro t ht x
    refine ⟨trivial, ?_⟩
    rw [zero_sub]
    exact within_of_at (E := V) (hreal t ⟨ht.1,ht.2.le⟩ x).2 (Ici 0)
  · intro T hT
    refine ⟨B + 12*r, ?_⟩
    intro t ht x
    have hz := hb (show t ∈ Icc 0 τ from ⟨ht.1,ht.2.trans hT.2.le⟩) x
    have hstate : ‖physicalField e t x‖ ≤ B := hB _ (mem_closedBall.mpr ((dist_zero_right _).le.trans hz))
    let k := Geometry.coeff (Yfield e.q (t,x))
    let p := pfield e.q (t,x)
    have hp : ‖p‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonempty _).2
      intro i
      fin_cases i
      · exact (norm_le_pi_norm (e.q (t,x)) 3).trans hz
      · exact (norm_le_pi_norm (e.q (t,x)) 4).trans hz
      · exact (norm_le_pi_norm (e.q (t,x)) 5).trans hz
    have hk : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Geometry.chart_r_bounds _).1)
    have hRL : (k.J*k.Rhat)*k.L = 1 := mul_eq_one_comm.mp (Geometry.Coeff.left_right_physical k hk)
    have hx : deriv (physicalField e t) x = (k.J*k.Rhat).mulVec p := by
      have he : k.L.mulVec (deriv (physicalField e t) x) = p :=
        (hreal t ⟨ht.1, ht.2.trans hT.2.le⟩ x).1
      rw [← he, Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
    rw [hx]
    exact add_le_add hstate ((Bounds.right_bound _ p).trans (by linarith))
  · intro t ht x
    exact (hreal t ⟨ht.1, ht.2.trans hτ.le⟩ x).1

end MajdaGradientBlowup.Drivers
