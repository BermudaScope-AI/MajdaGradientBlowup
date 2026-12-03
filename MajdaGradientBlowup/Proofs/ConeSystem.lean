import MajdaGradientBlowup.Proofs.ConeLeibniz
import MajdaGradientBlowup.Proofs.Statement
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Differential energy identity used in the proof of v10, Lemma 2.5. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace MajdaGradientBlowup.Proofs.ConeEnergy

abbrev ST := ℝ × ℝ
abbrev TimeSlab (T : ℝ) : Set ST := Icc 0 T ×ˢ univ
private abbrev openSlab (T : ℝ) : Set ST := Ioo 0 T ×ˢ univ

abbrev Bilinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ST → Bilinear E) (w : ST → E) (t x : ℝ) : ℝ := S (t,x) (w (t,x)) (w (t,x))

private theorem diffOnInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ST → E} {T : ℝ} (hg : ContDiffOn ℝ 1 g (TimeSlab T))
    {p : ST} (hp : p ∈ openSlab T) : DifferentiableAt ℝ g p := by
  have hi : openSlab T ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  exact (hg.differentiableOn_one _ ⟨⟨hp.1.1.le,hp.1.2.le⟩,trivial⟩).differentiableAt
    (mem_of_superset hi (fun _ hz ↦ ⟨⟨hz.1.1.le,hz.1.2.le⟩,trivial⟩))

private theorem quadDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ST → Bilinear E} {w : ST → E} {p : ST} (v : ST)
    (hS : DifferentiableAt ℝ S p) (hw : DifferentiableAt ℝ w p) :
    fderiv ℝ (density S w).uncurry p v =
      (fderiv ℝ S p v) (w p) (w p) +
        S p (fderiv ℝ w p v) (w p) + S p (w p) (fderiv ℝ w p v) := by
  change fderiv ℝ (fun z ↦ S z (w z) (w z)) p v = _
  rw [fderiv_clm_apply (hS.clm_apply hw) hw, fderiv_clm_apply hS hw]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm]

/-- The actual differential identity (v10, equation (6)), in bilinear notation.
S and B are the symmetrizer and its flux already evaluated along u. The linear
difference equation is imposed only at the point at which the identity is evaluated. -/
theorem difference_current_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S B : ST → Bilinear E} {w : ST → E} {p : ST} (A : E →L[ℝ] E) (f : E)
    (hS : DifferentiableAt ℝ S p) (hB : DifferentiableAt ℝ B p)
    (hw : DifferentiableAt ℝ w p) (hss : ∀ x y, S p x y = S p y x)
    (hbs : ∀ x y, B p x y = B p y x)
    (hBA : ∀ x y, B p x y = S p x (A y))
    (hPDE : fderiv ℝ w p (1,0) + A (fderiv ℝ w p (0,1)) = f) :
    divCurrent (density S w) (density B w) p.1 p.2 =
      (fderiv ℝ B p (0,1)) (w p) (w p) + 2 * S p (w p) f +
      (fderiv ℝ S p (1,0)) (w p) (w p) := by
  unfold divCurrent
  change fderiv ℝ (density S w).uncurry p (1,0) + fderiv ℝ (density B w).uncurry p (0,1) = _
  rw [quadDeriv _ hS hw, quadDeriv _ hB hw, hss (fderiv ℝ w p (1,0)),
    hbs (fderiv ℝ w p (0,1)), hBA (w p), ← hPDE, map_add]
  ring

private theorem formBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Bilinear E) (w v : E) : B w v ≤ ‖B‖ * ‖w‖ * ‖v‖ :=
  (le_abs_self _).trans ((B w).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg v)))

private theorem apply_unit_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ST →L[ℝ] F} {M : ℝ} (h : ‖L‖ ≤ M) {a : ST} (ha : ‖a‖ = 1) : ‖L a‖ ≤ M := by
  calc _ ≤ ‖L‖ * ‖a‖ := L.le_opNorm _
       _ = _ := by rw [ha,mul_one]
       _ ≤ _ := h

/-- On the compact backwards-cone rectangle every first derivative needed in (6)
has a finite bound that is uniform up to both time endpoints. -/
theorem exists_fderiv_bound_on_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ST → E} {T : ℝ} (hT : 0 < T) (X : ℝ) (hg : ContDiffOn ℝ 1 g (TimeSlab T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (left T X t) (right T X t),
      ‖fderiv ℝ g (t,x)‖ ≤ C := by
  have hud : UniqueDiffOn ℝ (TimeSlab T) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hrect : Icc (0:ℝ) T ×ˢ Icc (X-T) (X+T) ⊆ TimeSlab T := fun _ h ↦ ⟨h.1,trivial⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hg.continuousOn_fderivWithin hud le_rfl).mono hrect)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x hx
  have hmem : TimeSlab T ∈ 𝓝 (t,x) := mem_of_superset
    ((isOpen_Ioo.prod (isOpen_univ : IsOpen (univ : Set ℝ))).mem_nhds
      (show (t,x) ∈ openSlab T from ⟨ht,trivial⟩))
    (fun _ hz ↦ ⟨⟨hz.1.1.le,hz.1.2.le⟩,trivial⟩)
  rw [← fderivWithin_of_mem_nhds hmem]
  apply le_trans _ (le_max_left _ _)
  apply hC
  refine ⟨⟨ht.1.le,ht.2.le⟩,?_,?_⟩ <;> dsimp [left,right] at hx <;> linarith [ht.1,hx.1,hx.2]

private theorem exists_bound_on_rectangle {E : Type*} [NormedAddCommGroup E]
    {g : ST → E} {T X : ℝ} (hg : ContinuousOn g (TimeSlab T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (X-T) (X+T), ‖g (t,x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (fun _ hz ↦ ⟨hz.1,trivial⟩) :
      ContinuousOn g (Icc 0 T ×ˢ Icc (X-T) (X+T)))
  exact ⟨max C 0, le_max_right _ _, fun t ht x hx ↦ (hC (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- The linear symmetric difference equation has zero difference at the cone apex.
The assumptions supply the symmetrizer's coercivity and the spectral boundary sign
on this cone. The differential energy estimate and every subsequent analytic step
are established in Lean. -/
theorem linear_difference_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S B : ST → Bilinear E} {w f : ST → E} {A : ST → E →L[ℝ] E} {T X a K : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hK : 0 ≤ K)
    (hw : ContDiffOn ℝ 1 w (TimeSlab T))
    (hS : ContDiffOn ℝ 1 S (TimeSlab T)) (hB : ContDiffOn ℝ 1 B (TimeSlab T))
    (hss : ∀ p x y, S p x y = S p y x) (hbs : ∀ p x y, B p x y = B p y x)
    (hBA : ∀ p x y, B p x y = S p x (A p y))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (left T X t) (right T X t),
      a * ‖w (t,x)‖^2 ≤ density S w t x)
    (hpm : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (left T X t) (right T X t),
      0 ≤ density S w t x + density B w t x ∧ 0 ≤ density S w t x - density B w t x)
    (hinit : ∀ x, w (0,x) = 0)
    (hPDE : ∀ t ∈ Ioo 0 T, ∀ x, fderiv ℝ w (t,x) (1,0) +
      A (t,x) (fderiv ℝ w (t,x) (0,1)) = f (t,x))
    (hf : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (left T X t) (right T X t),
      ‖f (t,x)‖ ≤ K * ‖w (t,x)‖) : w (T,X) = 0 := by
  obtain ⟨CS,hCS,hsd⟩ := exists_fderiv_bound_on_cone hT X hS
  obtain ⟨CB,hCB,hbd⟩ := exists_fderiv_bound_on_cone hT X hB
  obtain ⟨M,hM,hm⟩ := exists_bound_on_rectangle (X := X) hS.continuousOn
  let Z := CB + 2*M*K + CS
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have sub : openSlab T ⊆ TimeSlab T := fun _ h ↦ ⟨⟨h.1.1.le,h.1.2.le⟩,trivial⟩
  have eC : ContDiffOn ℝ 1 (density S w).uncurry (TimeSlab T) := (hS.clm_apply hw).clm_apply hw
  have qC : ContDiffOn ℝ 1 (density B w).uncurry (TimeSlab T) := (hB.clm_apply hw).clm_apply hw
  have henergy := apex_zero_of_divCurrent (T := T) (X := X) (C := Z/a) hT eC.continuousOn
    (eC.mono sub) (qC.mono sub)
    (fun x ↦ by simp [density,hinit])
    (fun t ht x hx ↦ (mul_nonneg ha.le (sq_nonneg _)).trans (hpos _ ⟨ht.1,ht.2.le⟩ _ hx)) ?_ ?_
  · have hx : X ∈ Icc (left T X T) (right T X T) := by simp [left,right]
    have h := hpos T (right_mem_Icc.mpr hT.le) X hx
    rw [henergy] at h
    by_contra hne
    exact (not_lt_of_ge h) (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  · intro t ht x hx
    let p : ST := (t,x)
    have hp : p ∈ openSlab T := ⟨ht,trivial⟩
    have h01 : ‖((0,1):ST)‖ = 1 := by simp [Prod.norm_def]
    have h10 : ‖((1,0):ST)‖ = 1 := by simp [Prod.norm_def]
    have dB : ‖fderiv ℝ B p (0,1)‖ ≤ CB :=
      apply_unit_bound (L := fderiv ℝ B p) (hbd t ht x hx) h01
    have dS : ‖fderiv ℝ S p (1,0)‖ ≤ CS :=
      apply_unit_bound (L := fderiv ℝ S p) (hsd t ht x hx) h10
    have hrect : x ∈ Icc (X-T) (X+T) := by
      dsimp [left,right] at hx
      constructor <;> linarith [ht.1,hx.1,hx.2]
    have hbnd := hm t ⟨ht.1.le,ht.2.le⟩ x hrect
    have estB := (formBound (fderiv ℝ B p (0,1)) (w p) (w p)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dB (norm_nonneg _)) (norm_nonneg _)
    have estS := (formBound (fderiv ℝ S p (1,0)) (w p) (w p)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dS (norm_nonneg _)) (norm_nonneg _)
    have estF := (formBound (S p) (w p) (f p)).trans <| calc
      _ ≤ (M * ‖w p‖) * ‖f p‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (M * ‖w p‖) * (K * ‖w p‖) := mul_le_mul_of_nonneg_left (hf t ht x hx)
        (mul_nonneg hM (norm_nonneg _))
    rw [difference_current_identity (A p) (f p) (diffOnInterior hS hp)
      (diffOnInterior hB hp) (diffOnInterior hw hp) (hss p) (hbs p) (hBA p) (hPDE t ht x)]
    have hco := hpos t ⟨ht.1.le,ht.2.le⟩ x hx
    have hh : Z * ‖w p‖ ^ 2 ≤ (Z/a) * density S w t x := by
      calc _ = (Z/a) * (a * ‖w p‖^2) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hco (div_nonneg hz ha.le)
    apply le_trans _ hh
    dsimp only [Z]
    nlinarith only [estF, estB, estS]
  · intro t ht
    have hl := left_le_right ht.2.le X
    exact ⟨(hpm t ht _ (right_mem_Icc.mpr hl)).1,(hpm t ht _ (left_mem_Icc.mpr hl)).2⟩

/-- The quasilinear equation in the t and x jets of the joint C¹ field, at an
interior point. It is obtained from the conservation-law derivative in v10. -/
theorem classical_jet {m : ℕ} {F : MajdaGradientBlowup.State m → MajdaGradientBlowup.State m}
    {u : MajdaGradientBlowup.Field m} {φ : ℝ → MajdaGradientBlowup.State m} {T : ℝ}
    (hF : Differentiable ℝ F) (hu : MajdaGradientBlowup.Proofs.C1SolutionOn univ F φ u (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    fderiv ℝ u.uncurry (t,x) (1,0) + fderiv ℝ F (u t x) (fderiv ℝ u.uncurry (t,x) (0,1)) = 0 := by
  have hdiff := (diffOnInterior (g := u.uncurry) hu.1 (p := (t,x)) ⟨ht,trivial⟩).hasFDerivAt
  have h1 := hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 := hdiff.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have h3 := (hF (u t x)).hasFDerivAt.comp_hasDerivAt x h2
  have h4 := ((hu.2.2 t ⟨ht.1.le,ht.2.le⟩ x).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hdt := h1.unique h4
  have hdx : deriv (fun y ↦ F (u t y)) x =
      fderiv ℝ F (u t x) (fderiv ℝ u.uncurry (t,x) (0,1)) := h3.deriv
  rw [hdx] at hdt
  rw [hdt,neg_add_cancel]

/-- Application of the cone energy proof to a smooth quasilinear flux.
The structural assumptions are precisely the symmetrizer, its symmetric flux,
compact-uniform coercivity and the boundary speed inequality in bilinear notation.
There are no derivative bounds or energy estimates on the solutions among the premises. -/
theorem quasilinear_equality {m : ℕ} {F : MajdaGradientBlowup.State m → MajdaGradientBlowup.State m}
    (hF : ContDiff ℝ 2 F) (S B : MajdaGradientBlowup.State m → Bilinear (MajdaGradientBlowup.State m))
    (hS : ContDiff ℝ 1 S) (hB : ContDiff ℝ 1 B)
    (hss : ∀ p x y, S p x y = S p y x) (hbs : ∀ p x y, B p x y = B p y x)
    (hBA : ∀ p x y, B p x y = S p x (fderiv ℝ F p y))
    (hcoer : ∀ K : Set (MajdaGradientBlowup.State m), IsCompact K →
      ∃ a : ℝ, 0 < a ∧ ∀ U ∈ K, ∀ z, a * ‖z‖^2 ≤ S U z z)
    (hpm : ∀ U z, 0 ≤ S U z z + B U z z ∧ 0 ≤ S U z z - B U z z)
    {u v : MajdaGradientBlowup.Field m} {φ : ℝ → MajdaGradientBlowup.State m} {T : ℝ}
    (hu : MajdaGradientBlowup.Proofs.C1SolutionOn univ F φ u (Icc 0 T))
    (hv : MajdaGradientBlowup.Proofs.C1SolutionOn univ F φ v (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  intro t ht X
  rcases ht.1.eq_or_lt with hzero | htime
  · rw [←hzero,hu.2.1,hv.2.1]
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hu := hu.restrict hsub
  have hv := hv.restrict hsub
  let U := u.uncurry
  let V := v.uncurry
  let A := fderiv ℝ F
  let W : ST → MajdaGradientBlowup.State m := fun p ↦ U p - V p
  let f : ST → MajdaGradientBlowup.State m := fun p ↦ (A (V p) - A (U p)) (fderiv ℝ V p (0,1))
  have hU : ContDiffOn ℝ 1 U (TimeSlab t) := hu.1
  have hV : ContDiffOn ℝ 1 V (TimeSlab t) := hv.1
  obtain ⟨RU,hRU,dU⟩ := exists_bound_on_rectangle (X := X) hU.continuousOn
  obtain ⟨RV,hRV,dV⟩ := exists_bound_on_rectangle (X := X) hV.continuousOn
  let ball := Metric.closedBall (0 : MajdaGradientBlowup.State m) (max RU RV)
  have bc : IsCompact ball := isCompact_closedBall _ _
  have hAc : ContDiff ℝ 1 A := hF.fderiv_right (by decide)
  obtain ⟨L,hL⟩ := hAc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) bc
  obtain ⟨a,ha,hco⟩ := hcoer ball bc
  obtain ⟨MV,hMV,hvx⟩ := exists_fderiv_bound_on_cone htime X hV
  have points (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) (hy : y ∈ Icc (left t X s) (right t X s)) :
      U (s,y) ∈ ball ∧ V (s,y) ∈ ball := by
    have hyr : y ∈ Icc (X-t) (X+t) := by
      dsimp [left,right] at hy
      constructor <;> linarith [hy.1,hy.2,hs.1]
    exact ⟨Metric.mem_closedBall.mpr (by simpa using (dU s hs y hyr).trans (le_max_left RU RV)),
      Metric.mem_closedBall.mpr (by simpa using (dV s hs y hyr).trans (le_max_right RU RV))⟩
  have heq : W (t,X) = 0 := by
    apply linear_difference_zero (S := S ∘ U) (B := B ∘ U) (A := A ∘ U) (f := f)
      htime ha (K := (L : ℝ)*MV) (mul_nonneg L.coe_nonneg hMV)
      (hU.sub hV) (hS.comp_contDiffOn hU) (hB.comp_contDiffOn hU)
      (fun p ↦ hss (U p)) (fun p ↦ hbs (U p)) (fun p ↦ hBA (U p))
      (fun s hs y hy ↦ hco (U (s,y)) (points s hs y hy).1 (W (s,y)))
      (fun s _ y _ ↦ hpm (U (s,y)) (W (s,y)))
      (fun y ↦ by simp [U,V,hu.2.1,hv.2.1])
    · intro s hs y
      let p : ST := (s,y)
      have hp : p ∈ openSlab t := ⟨hs,trivial⟩
      have hu0 := classical_jet (hF.differentiable (by decide)) hu hs y
      have hv0 := classical_jet (hF.differentiable (by decide)) hv hs y
      have hu1 : fderiv ℝ U p (1,0) = -A (U p) (fderiv ℝ U p (0,1)) := eq_neg_of_add_eq_zero_left hu0
      have hv1 : fderiv ℝ V p (1,0) = -A (V p) (fderiv ℝ V p (0,1)) := eq_neg_of_add_eq_zero_left hv0
      change fderiv ℝ W p (1,0) + A (U p) (fderiv ℝ W p (0,1)) = f p
      dsimp only [W,f]
      rw [fderiv_fun_sub (diffOnInterior hU hp) (diffOnInterior hV hp)]
      simp only [sub_apply,map_sub,hu1,hv1]
      abel
    · intro s hs y hy
      let p : ST := (s,y)
      have pts := points s ⟨hs.1.le,hs.2.le⟩ y hy
      have hLip : ‖A (V p)-A (U p)‖ ≤ (L : ℝ)*‖W p‖ := by
        simpa [dist_eq_norm, W, norm_sub_rev] using hL.dist_le_mul (V p) pts.2 (U p) pts.1
      have h01 : ‖((0,1):ST)‖ = 1 := by simp [Prod.norm_def]
      have hgrad : ‖fderiv ℝ V p (0,1)‖ ≤ MV := by
        calc _ ≤ ‖fderiv ℝ V p‖ * ‖((0,1):ST)‖ := (fderiv ℝ V p).le_opNorm _
             _ = ‖fderiv ℝ V p‖ := by rw [h01,mul_one]
             _ ≤ MV := hvx s hs y hy
      calc ‖f (s,y)‖ ≤ ‖A (V p)-A (U p)‖ * ‖fderiv ℝ V p (0,1)‖ := (A (V p)-A (U p)).le_opNorm _
           _ ≤ ((L:ℝ)*‖W p‖) * MV := mul_le_mul hLip hgrad (norm_nonneg _) (by positivity)
           _ = ((L:ℝ)*MV) * ‖W p‖ := by ring
  exact sub_eq_zero.mp heq

end MajdaGradientBlowup.Proofs.ConeEnergy

