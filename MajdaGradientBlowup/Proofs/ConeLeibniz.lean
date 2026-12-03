import MajdaGradientBlowup.Proofs.ConeEnergy
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval ContDiff
namespace MajdaGradientBlowup.Proofs.ConeEnergy

private abbrev slab (T : ℝ) := Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ)

private theorem slice_continuous {f : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hf : ContinuousOn f.uncurry (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Continuous (f t) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, trivial⟩)

/-- Differentiation under an actual, fixed interval integral, on the open time strip.
Bounds for the dominating function follow from continuity on a compact rectangle. -/
theorem fixedIntegral_deriv {f ft : ℝ → ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (hf : ContinuousOn f.uncurry (slab T)) (hc : ContinuousOn ft.uncurry (slab T))
    (hd : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun t ↦ f t y) (ft s y) s) :
    HasDerivAt (fun s ↦ ∫ y in (-1:ℝ)..1, f s y) (∫ y in (-1:ℝ)..1, ft t y) t := by
  let J := Icc (t / 2) ((t + T) / 2)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hsub : J ⊆ Ioo 0 T := by
    intro s hs
    have h := hs.1; have h' := hs.2
    constructor <;> linarith [ht.1, ht.2]
  have hh : ContinuousOn ft.uncurry (J ×ˢ Icc (-1:ℝ) 1) :=
    hc.mono (fun _ h ↦ ⟨hsub h.1, trivial⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  have hi : ∀ s ∈ J, Continuous (f s) := fun s hs ↦ slice_continuous hf (hsub hs)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s)
      (volume.restrict (uIoc (-1:ℝ) 1)) := by
    filter_upwards [hJ] with s hs using (hi s hs).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f) (F' := ft) (bound := fun _ ↦ B) hJ hm
    ((slice_continuous hf ht).intervalIntegrable _ _)
    (slice_continuous hc ht).aestronglyMeasurable
    (Eventually.of_forall fun y hy s hs ↦ hB (s,y) ⟨hs, by
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
      exact Ioc_subset_Icc_self hy⟩)
    (intervalIntegrable_const) (Eventually.of_forall fun y _ s hs ↦ hd s (hsub hs) y)).2

private def ray (T X t y : ℝ) := X + (T-t)*y

theorem mass_eq_fixed (e : ℝ → ℝ → ℝ) (T X t : ℝ) :
    mass e T X t = ∫ y in (-1:ℝ)..1, (T-t) * e t (ray T X t y) := by
  rw [intervalIntegral.integral_const_mul]
  simpa [mass, left, right, ray, sub_eq_add_neg, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (-1:ℝ)) (b := 1) (e t) (T-t) X).symm

/-- Continuity at both ends of the time strip uses only relative continuity of the
energy density on the closed strip. -/
theorem mass_continuousOn {e : ℝ → ℝ → ℝ} {T X : ℝ}
    (he : ContinuousOn e.uncurry (Icc 0 T ×ˢ univ)) :
    ContinuousOn (mass e T X) (Icc 0 T) := by
  apply continuousOn_iff_continuous_restrict.mpr
  let f : Icc (0:ℝ) T → ℝ → ℝ := fun t y ↦ (T-(t:ℝ)) * e t (ray T X t y)
  have hpath : Continuous (fun p : Icc (0:ℝ) T × ℝ ↦
      ((p.1 : ℝ), ray T X p.1 p.2)) := by unfold ray; fun_prop
  have hem : Continuous (fun p : Icc (0:ℝ) T × ℝ ↦ e p.1 (ray T X p.1 p.2)) :=
    he.comp_continuous hpath (fun p ↦ ⟨p.1.property, trivial⟩)
  have hfc : Continuous f.uncurry := by
    change Continuous (fun p : Icc (0:ℝ) T × ℝ ↦ (T-(p.1:ℝ)) * e p.1 (ray T X p.1 p.2))
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hem
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hfc (-1) 1
  exact hI.congr (fun t ↦ (mass_eq_fixed e T X t).symm)

/-- Pointwise divergence of the true scalar energy current, written with Fréchet
derivatives of the joint density and flux. -/
def divCurrent (e q : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  fderiv ℝ e.uncurry (s,x) (1,0) + fderiv ℝ q.uncurry (s,x) (0,1)

private theorem eval_time (L : (ℝ × ℝ) →L[ℝ] ℝ) (y : ℝ) :
    L (1,-y) = L (1,0) - y * L (0,1) := by
  have h : ((1,-y) : ℝ × ℝ) = (1,0) - y • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [h, map_sub, map_smul]
  rfl

private theorem eval_space (L : (ℝ × ℝ) →L[ℝ] ℝ) (a : ℝ) :
    L (0,a) = a * L (0,1) := by
  have h : ((0,a) : ℝ × ℝ) = a • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [h, map_smul]
  rfl

/-- The moving-interval Leibniz identity (v10, the proof of Lemma 2.5, lines 461–470).
The proof differentiates the equivalent integral on the fixed interval [-1,1]
and applies the fundamental theorem of calculus to its spatial flux. -/
theorem moving_mass_hasDerivAt {e q : ℝ → ℝ → ℝ} {T X t : ℝ} (ht : t ∈ Ioo 0 T)
    (he : ContDiffOn ℝ 1 e.uncurry (Ioo 0 T ×ˢ univ))
    (hq : ContDiffOn ℝ 1 q.uncurry (Ioo 0 T ×ˢ univ)) :
    HasDerivAt (mass e T X)
      (-(e t (right T X t) + q t (right T X t)) -
       (e t (left T X t) - q t (left T X t)) + mass (divCurrent e q) T X t) t := by
  let P (z : ℝ × ℝ) : ℝ × ℝ := (z.1,ray T X z.1 z.2)
  have hP : Continuous P := by dsimp [P, ray]; fun_prop
  have hPmem : MapsTo P (slab T) (slab T) := fun _ hz ↦ ⟨hz.1,trivial⟩
  have ho : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  let de := fderiv ℝ e.uncurry
  let dq := fderiv ℝ q.uncurry
  have hce : ContinuousOn (fun z ↦ e z.1 (ray T X z.1 z.2)) (slab T) :=
    he.continuousOn.comp hP.continuousOn hPmem
  have hJed : ContinuousOn (fun z ↦ de (P z)) (slab T) :=
    (he.continuousOn_fderiv_of_isOpen ho le_rfl).comp hP.continuousOn hPmem
  have hJqd : ContinuousOn (fun z ↦ dq (P z)) (slab T) :=
    (hq.continuousOn_fderiv_of_isOpen ho le_rfl).comp hP.continuousOn hPmem
  have deAt (s y : ℝ) (hs : s ∈ Ioo 0 T) : HasFDerivAt e.uncurry
      (de (P (s,y))) (P (s,y)) :=
    ((he.differentiableOn_one (P (s,y)) ⟨hs,trivial⟩).differentiableAt
      (ho.mem_nhds ⟨hs,trivial⟩)).hasFDerivAt
  have dqAt (s y : ℝ) (hs : s ∈ Ioo 0 T) : HasFDerivAt q.uncurry
      (dq (P (s,y))) (P (s,y)) :=
    ((hq.differentiableOn_one (P (s,y)) ⟨hs,trivial⟩).differentiableAt
      (ho.mem_nhds ⟨hs,trivial⟩)).hasFDerivAt
  let a (s y : ℝ) := (T-s) * e s (ray T X s y)
  let at' (s y : ℝ) := -(e s (ray T X s y)) + (T-s) * de (P (s,y)) (1,-y)
  have hca : ContinuousOn a.uncurry (slab T) :=
    (continuous_const.sub continuous_fst).continuousOn.mul hce
  have hcat : ContinuousOn at'.uncurry (slab T) := by
    have hv : Continuous (fun z : ℝ × ℝ ↦ ((1,-z.2) : ℝ × ℝ)) := by fun_prop
    exact hce.neg.add ((continuous_const.sub continuous_fst).continuousOn.mul
      (hJed.clm_apply hv.continuousOn))
  have ha (s : ℝ) (hs : s ∈ Ioo 0 T) (y : ℝ) :
      HasDerivAt (fun s ↦ a s y) (at' s y) s := by
    have hpath : HasDerivAt (fun s ↦ (s,ray T X s y)) (1,-y) s := by
      simpa [ray] using (hasDerivAt_id s).prodMk
        ((((hasDerivAt_const s T).sub (hasDerivAt_id s)).mul_const y).const_add X)
    have hh := (deAt s y hs).comp_hasDerivAt s hpath
    apply (((hasDerivAt_const s T).sub (hasDerivAt_id s)).fun_mul hh).congr_deriv
    change (0 - 1) * e s (ray T X s y) + (T-s)*de (P (s,y)) (1,-y) =
      -(e s (ray T X s y)) + (T-s)*de (P (s,y)) (1,-y)
    ring
  have hda := fixedIntegral_deriv ht hca hcat ha
  have htime : HasDerivAt (mass e T X) (∫ y in (-1:ℝ)..1, at' t y) t := by
    convert hda using 1
    funext s
    exact mass_eq_fixed e T X s
  let jb (y : ℝ) := y * e t (ray T X t y) + q t (ray T X t y)
  have hy (y : ℝ) : HasDerivAt jb
      ((T-t)*divCurrent e q t (ray T X t y) - at' t y) y := by
    have hpath : HasDerivAt (fun y ↦ (t,ray T X t y)) (0,T-t) y := by
      simpa [ray] using (hasDerivAt_const y t).prodMk
        (((hasDerivAt_id y).const_mul (T-t)).const_add X)
    have h1 := (deAt t y ht).comp_hasDerivAt y hpath
    have h2 := (dqAt t y ht).comp_hasDerivAt y hpath
    apply (((hasDerivAt_id y).fun_mul h1).fun_add h2).congr_deriv
    change 1 * e t (ray T X t y) + y * de (P (t,y)) (0,T-t) + dq (P (t,y)) (0,T-t) =
      (T-t) * (de (P (t,y)) (1,0) + dq (P (t,y)) (0,1)) -
        (-(e t (ray T X t y)) + (T-t) * de (P (t,y)) (1,-y))
    rw [eval_time (de (P (t,y))) y, eval_space (de (P (t,y))) (T-t),
      eval_space (dq (P (t,y))) (T-t)]
    ring
  have hdcont : Continuous (fun y ↦ divCurrent e q t (ray T X t y)) := by
    have h := (hJed.clm_apply (continuousOn_const (c := ((1,0) : ℝ × ℝ)))).add
      (hJqd.clm_apply (continuousOn_const (c := ((0,1) : ℝ × ℝ))))
    exact slice_continuous (f := fun s y ↦ divCurrent e q s (ray T X s y)) h ht
  have h1i : IntervalIntegrable (fun y ↦ (T-t) * divCurrent e q t (ray T X t y))
      volume (-1:ℝ) 1 := (continuous_const.mul hdcont).intervalIntegrable _ _
  have h2i := (slice_continuous hcat ht).intervalIntegrable (μ := volume) (-1:ℝ) 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hy y) (a := (-1:ℝ)) (b := 1) (h1i.sub h2i)
  rw [intervalIntegral.integral_sub h1i h2i] at hFTC
  have hj1 : jb 1 = e t (right T X t) + q t (right T X t) := by simp [jb,ray,right]
  have hjm : jb (-1) = -(e t (left T X t)) + q t (left T X t) := by
    simp [jb,ray,left,sub_eq_add_neg]
  rw [hj1,hjm] at hFTC
  rw [← mass_eq_fixed] at hFTC
  convert htime using 1; linarith

/-- The scalar finite-speed energy principle on the manuscript's actual cone.
The divergence and boundary hypotheses here are about pointwise densities. The moving
integral identity and the zero-energy conclusion are proved, not hypotheses. -/
theorem apex_zero_of_divCurrent {e q : ℝ → ℝ → ℝ} {T X C : ℝ} (hT : 0 < T)
    (hec : ContinuousOn e.uncurry (Icc 0 T ×ˢ univ))
    (he : ContDiffOn ℝ 1 e.uncurry (Ioo 0 T ×ˢ univ))
    (hq : ContDiffOn ℝ 1 q.uncurry (Ioo 0 T ×ˢ univ))
    (hinit : ∀ x, e 0 x = 0)
    (hn : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (left T X t) (right T X t), 0 ≤ e t x)
    (hb : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (left T X t) (right T X t),
      divCurrent e q t x ≤ C * e t x)
    (hs : ∀ t ∈ Ioo 0 T, 0 ≤ e t (right T X t) + q t (right T X t) ∧
      0 ≤ e t (left T X t) - q t (left T X t)) :
    e T X = 0 := by
  have ho : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have he' := he.continuousOn_fderiv_of_isOpen ho le_rfl
  have hq' := hq.continuousOn_fderiv_of_isOpen ho le_rfl
  have hdc : ContinuousOn (divCurrent e q).uncurry (slab T) :=
    (he'.clm_apply continuousOn_const).add (hq'.clm_apply continuousOn_const)
  have hvan := zero_on_open_cone_of_balance (C := C) (e := e) (q := q)
    (r := divCurrent e q) hT (mass_continuousOn hec) hinit
    (fun t ht ↦ (slice_continuous hec ⟨ht.1,ht.2.le⟩).continuousOn)
    (fun t ht ↦ (slice_continuous hdc ht).continuousOn) hn hb hs
    (fun t ht ↦ moving_mass_hasDerivAt ht he hq)
  have hline : EqOn (fun t ↦ e t X) (fun _ ↦ 0) (Ico 0 T) := by
    intro s hs'
    apply hvan s hs' X
    constructor <;> dsimp [left,right] <;> linarith [hs'.2]
  have hcc : ContinuousOn (fun t ↦ e t X) (Icc 0 T) :=
    hec.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h,trivial⟩)
  exact hline.of_subset_closure hcc continuousOn_const Ico_subset_Icc_self
    (by rw [closure_Ico hT.ne]) (right_mem_Icc.mpr hT.le)

end MajdaGradientBlowup.Proofs.ConeEnergy

