import MajdaGradientBlowup.TransportJets
import MajdaGradientBlowup.Compatibility
import Mathlib.Analysis.Calculus.MeanValue

/-! Evaluation of genuine spatial C¹ profiles and return from characteristic coordinates. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
open MajdaGradientBlowup.Compatibility

namespace MajdaGradientBlowup.Transport

local instance : NormedAddCommGroup (SpatialC1 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := SpatialC1) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

private theorem profile_lip (u : SpatialC1) : LipschitzWith ‖u‖₊ u.val.1 := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (u.property x).differentiableAt)
  intro x
  rw [(u.property x).deriv]
  change ‖u.val.2 x‖ ≤ ‖u‖
  exact (BoundedContinuousFunction.norm_coe_le_norm u.val.2.toBCF x).trans (le_max_right _ _)

theorem evalValue_lip : LipschitzWith 1 (evalValue : ℝ → SpatialC1 →L[ℝ] ℝ) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm]
  simp only [NNReal.coe_one, one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ dist_nonneg
  intro u
  change ‖u.val.1 x - u.val.1 y‖ ≤ dist x y * ‖u‖
  rw [← dist_eq_norm, mul_comm]
  exact (profile_lip u).dist_le_mul x y

theorem sampleSlope_continuous : Continuous (fun z : SpatialC1 × ℝ ↦ z.1.val.2 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1 (fun u ↦ u.val.2.continuous)
  intro x
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [NNReal.coe_one, one_mul]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := u.val.2.toBCF) (g := v.val.2.toBCF) x).trans
    (le_max_right _ _)

def evaluate (z : SpatialC1 × ℝ) : ℝ := z.1.val.1 z.2

def evalDifferential (z : SpatialC1 × ℝ) : (SpatialC1 × ℝ) →L[ℝ] ℝ :=
  (evalValue z.2).comp (ContinuousLinearMap.fst ℝ SpatialC1 ℝ) +
    z.1.val.2 z.2 • ContinuousLinearMap.snd ℝ SpatialC1 ℝ

private theorem evaluation_remainder (p : SpatialC1 × ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun z : SpatialC1 × ℝ ↦
      ((z.1 - p.1).val.1 z.2) - ((z.1 - p.1).val.1 p.2)) 0 p := by
  apply (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ) (E := SpatialC1 × ℝ) (F := ℝ)).2
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : SpatialC1 × ℝ) hε] with h hh
  have hnorm : ‖h‖ < ε := (dist_zero_right h) ▸ (show dist h 0 < ε from hh)
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, sub_self, sub_zero,
    zero_apply]
  change ‖h.1.val.1 (p.2 + h.2) - h.1.val.1 p.2‖ ≤ ε * ‖h‖
  rw [← dist_eq_norm]
  calc _ ≤ ‖h.1‖ * dist (p.2 + h.2) p.2 := (profile_lip h.1).dist_le_mul _ _
       _ ≤ ε * ‖h‖ := by
         rw [dist_eq_norm, add_sub_cancel_left]
         exact mul_le_mul ((le_max_left _ _).trans hnorm.le) (le_max_right _ _)
           (norm_nonneg _) hε.le

private theorem derivative_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {g' : ℝ} (z : E × ℝ) (h : HasDerivAt g g' z.2) :
    HasFDerivAt (fun q : E × ℝ ↦ g q.2) (g' • ContinuousLinearMap.snd ℝ E ℝ) z :=
  h.comp_hasFDerivAt (f := Prod.snd) z (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ))

private theorem sum_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g r : E → ℝ} {L M : E →L[ℝ] ℝ} {z : E} (c : ℝ) (hf : HasFDerivAt f L z)
    (hg : HasFDerivAt g M z) (hr : HasFDerivAt r (0 : E →L[ℝ] ℝ) z) :
    HasFDerivAt ((f+g-(fun _ ↦ c))+r) (L+M) z := by
  change HasFDerivAt ((fun x ↦ (f+g) x-c)+r) _ _
  simpa only [add_zero] using ((hf.add hg).sub_const c).add hr

theorem evaluate_derivative (p : SpatialC1 × ℝ) : HasFDerivAt evaluate (evalDifferential p) p := by
  have h₁ := ((evalValue p.2).comp (ContinuousLinearMap.fst ℝ SpatialC1 ℝ)).hasFDerivAt (x := p)
  have h₂ := derivative_snd (E := SpatialC1) (g := fun x ↦ p.1.val.1 x) p (p.1.property p.2)
  have h := sum_derivatives (E := SpatialC1 × ℝ) (z := p)
    (f := evalValue p.2 ∘ Prod.fst) (g := fun z : SpatialC1 × ℝ ↦ p.1.val.1 z.2)
    (p.1.val.1 p.2) h₁ h₂ (evaluation_remainder p)
  have he : evaluate = ((evalValue p.2 ∘ Prod.fst) + (fun z : SpatialC1 × ℝ ↦ p.1.val.1 z.2) -
      (fun _ ↦ p.1.val.1 p.2)) + (fun z ↦ (z.1-p.1).val.1 z.2 - (z.1-p.1).val.1 p.2) := by
    funext z
    change z.1.val.1 z.2 = (z.1.val.1 p.2 + p.1.val.1 z.2 - p.1.val.1 p.2) +
      ((z.1.val.1 z.2 - p.1.val.1 z.2) - (z.1.val.1 p.2 - p.1.val.1 p.2))
    ring
  rw [he]
  exact h

theorem evaluate_C1 : ContDiff ℝ 1 evaluate := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun p ↦ (evaluate_derivative p).differentiableAt, ?_⟩
  have hd : fderiv ℝ evaluate = evalDifferential := funext fun p ↦ (evaluate_derivative p).fderiv
  rw [hd]
  have hval : Continuous (fun z : SpatialC1 × ℝ ↦ evalValue z.2) :=
    evalValue_lip.continuous.comp continuous_snd
  have hcomp := Continuous.clm_comp_const (E := SpatialC1 × ℝ) (F := SpatialC1) (G := ℝ)
    (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) hval
    (ContinuousLinearMap.fst ℝ SpatialC1 ℝ)
  exact hcomp.add (sampleSlope_continuous.smul continuous_const)

def unshift {m : ℕ} (c : State m) (v : ℝ → JetSpace m) (z : TX) : State m :=
  fun i ↦ evaluate (v z.1 i, z.2 - c i*z.1)

/-- The time derivative of a Picard solution is continuous on the closed interval. -/
theorem jetCurve_C1 {m : ℕ} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) {a b : ℝ} (hab : a < b) (v : ℝ → JetSpace m)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (jetRhs c f hf h0 t (v t)) (Icc a b) t) :
    ContDiffOn ℝ 1 v (Icc a b) := by
  have hs := uniqueDiffOn_Icc hab
  have cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ℝ → E) (rhs : ℝ → E)
      (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (rhs t) (Icc a b) t) : ContinuousOn w (Icc a b) :=
    fun t ht ↦ (hw t ht).continuousWithinAt
  have hc := cont (E := JetSpace m) v _ hv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨K, hK⟩ := jetMap_ball_lip hf M
  have hj : ContinuousOn (fun z : ℝ × JetSpace m ↦ jetRhs c f hf h0 z.1 z.2)
      (Icc a b ×ˢ closedBall 0 M) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
      (fun t _ ↦ jetRhs_ball_lip c hf h0 hK t)
      (fun w _ ↦ (jetRhs_time c hf h0 w).continuousOn)
  have hgraph : MapsTo (fun t ↦ (t,v t)) (Icc a b) (Icc a b ×ˢ closedBall 0 M) :=
    fun t ht ↦ ⟨ht, mem_closedBall.mpr ((dist_zero_right _).le.trans (hM t ht))⟩
  apply (contDiffOn_one_iff_derivWithin hs).2
  refine ⟨fun t ht ↦ (hv t ht).differentiableWithinAt, ?_⟩
  exact (hj.comp (continuousOn_id.prodMk hc) hgraph).congr
    (fun t ht ↦ (hv t ht).derivWithin (hs t ht))

theorem unshift_C1 {m : ℕ} (c : State m) {v : ℝ → JetSpace m} {I : Set ℝ}
    (hv : ContDiffOn ℝ 1 v I) : ContDiffOn ℝ 1 (unshift c v) (I ×ˢ Set.univ) := by
  apply contDiffOn_pi.mpr
  intro i
  have hm : MapsTo (Prod.fst : TX → ℝ) (I ×ˢ Set.univ) I := fun _ h ↦ h.1
  have hp := ((contDiffOn_pi.mp hv) i).comp contDiffOn_fst hm
  have hx : ContDiff ℝ 1 (fun z : TX ↦ z.2 - c i * z.1) :=
    contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  exact evaluate_C1.comp_contDiffOn (hp.prodMk hx.contDiffOn)

theorem unshift_space {m : ℕ} (c : State m) (v : ℝ → JetSpace m) (t x : ℝ) (i : Fin m) :
    HasDerivAt (fun y ↦ unshift c v (t,y) i) ((v t i).val.2 (x-c i*t)) x := by
  simpa [unshift, evaluate, Function.comp_def] using ((v t i).property (x-c i*t)).comp x
    ((hasDerivAt_id x).sub_const (c i*t))

private theorem jetRhs_value {m : ℕ} (c : State m) {f : State m → State m}
    (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (v : ℝ → JetSpace m) (t x : ℝ) (i : Fin m) :
    (jetRhs c f hf h0 t (v t) i).val.1 (x-c i*t) = f (unshift c v (t,x)) i := by
  change f (fun j ↦ (v t j).val.1 ((x-c i*t)+(c i-c j)*t)) i =
    f (fun j ↦ (v t j).val.1 (x-c j*t)) i
  have e (j : Fin m) : x - c i*t + (c i-c j)*t = x-c j*t := by ring
  simp only [e]

/-- Exact physical transport equation as a time derivative on the same time domain as
Picard's ODE; the spatial derivative is the usual two-sided derivative on the line. -/
theorem unshift_transport {m : ℕ} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (v : ℝ → JetSpace m) {I : Set ℝ} (t x : ℝ) (i : Fin m)
    (hv : HasDerivWithinAt v (jetRhs c f hf h0 t (v t)) I t) :
    HasDerivWithinAt (fun s ↦ unshift c v (s,x) i) (f (unshift c v (t,x)) i -
      c i * deriv (fun y ↦ unshift c v (t,y) i) x) I t := by
  rw [(unshift_space c v t x i).deriv]
  have hi := (hasDerivWithinAt_pi (φ := v) (φ' := jetRhs c f hf h0 t (v t))).mp hv i
  have hx : HasDerivAt (fun s ↦ x-c i*s) (-c i) t := by
    change HasDerivAt ((fun _ : ℝ ↦ x) - fun y : ℝ ↦ c i*y) _ _
    simpa using (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (c i))
  have h := (evaluate_derivative (v t i,x-c i*t)).comp_hasDerivWithinAt
    (f := fun s ↦ (v s i,x-c i*s)) t (hi.prodMk hx.hasDerivWithinAt)
  have he : evalDifferential (v t i,x-c i*t) (jetRhs c f hf h0 t (v t) i, -c i) =
      f (unshift c v (t,x)) i - c i*(v t i).val.2 (x-c i*t) := by
    change (jetRhs c f hf h0 t (v t) i).val.1 (x-c i*t) + (v t i).val.2 (x-c i*t) * (-c i) = _
    rw [jetRhs_value]
    ring
  rw [he] at h
  exact h

/-- A stationary component remains differentiable in the spatial C¹ norm, as required by
the compatibility theorem for the physical components. -/
theorem profileAt_zero_speed {m : ℕ} (c : State m) {v : ℝ → JetSpace m}
    (i : Fin m) (hc : c i = 0) {a b t : ℝ} (ht : t ∈ Ico a b) (x : ℝ)
    {v' : JetSpace m} (hv : HasDerivWithinAt v v' (Icc a b) t) :
    ProfileAt (fun z ↦ unshift c v z i) (t,x) := by
  refine ⟨fun s ↦ v s i, v' i, ?_, ?_⟩
  · intro s y
    simp [unshift, evaluate, hc, evalValue_apply]
  · have hi := (hasDerivWithinAt_pi (φ := v) (φ' := v')).mp hv i
    apply hi.mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

theorem unshift_interior_equation {m : ℕ} (c : State m) {f : State m → State m}
    (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (v : ℝ → JetSpace m) {a b t : ℝ}
    (hv : ∀ s ∈ Icc a b, HasDerivWithinAt v (jetRhs c f hf h0 s (v s)) (Icc a b) s)
    (ht : t ∈ Ioo a b) (x : ℝ) (i : Fin m) :
    d (1, c i) (fun z ↦ unshift c v z i) (t,x) = f (unshift c v (t,x)) i := by
  have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hz : Icc a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (t,x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hn Filter.univ_mem
  have hcurve := jetCurve_C1 c hf h0 (lt_trans ht.1 ht.2) v hv
  have hfield := ((contDiffOn_pi.mp (unshift_C1 c hcurve)) i) (t,x)
    (show (t,x) ∈ Icc a b ×ˢ (univ : Set ℝ) from ⟨Ioo_subset_Icc_self ht, trivial⟩)
  have hd := (hfield.contDiffAt hz).differentiableAt one_ne_zero
  have HT := (unshift_transport c hf h0 v t x i (hv t (Ioo_subset_Icc_self ht))).hasDerivAt hn
  have htime := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hspace := hd.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have hte : dt (fun z ↦ unshift c v z i) (t,x) = f (unshift c v (t,x)) i -
      c i * deriv (fun y ↦ unshift c v (t,y) i) x := htime.unique HT
  have hxe : deriv (fun y ↦ unshift c v (t,y) i) x = dx (fun z ↦ unshift c v z i) (t,x) :=
    hspace.deriv
  rw [char_decomp, hte, hxe]
  simp

/-- Local classical solutions of the diagonal semilinear transport equations on the line.
The initial functions are precisely the prescribed profiles, and time derivatives use the
closed existence interval, including the initial time. -/
theorem local_semilinear_classical {m : ℕ} (c : State m) {f : State m → State m}
    (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (v₀ : JetSpace m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ w : TX → State m,
      ContDiffOn ℝ 1 w (Icc 0 δ ×ˢ Set.univ) ∧
      (∀ x i, w (0,x) i = (v₀ i).val.1 x) ∧
      (∀ t ∈ Icc 0 δ, ∀ x i, HasDerivWithinAt (fun s ↦ w (s,x) i)
        (f (w (t,x)) i - c i * deriv (fun y ↦ w (t,y) i) x) (Icc 0 δ) t) ∧
      ∀ t ∈ Ico 0 δ, ∀ x i, c i = 0 → ProfileAt (fun z ↦ w z i) (t,x) := by
  obtain ⟨δ,hδ,v,hv0,hv⟩ := local_jet_comoving c hf h0 v₀
  refine ⟨δ,hδ,unshift c v,unshift_C1 c (jetCurve_C1 c hf h0 hδ v hv), ?_, ?_, ?_⟩
  · intro x i
    simp [unshift, evaluate, hv0]
  · exact fun t ht x i ↦ unshift_transport c hf h0 v t x i (hv t ht)
  · exact fun t ht x i hi ↦ profileAt_zero_speed c i hi ht x (hv t (mem_Icc_of_Ico ht))

end MajdaGradientBlowup.Transport
