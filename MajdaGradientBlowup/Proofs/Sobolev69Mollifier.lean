import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The time product rule and mollifier limit for the per-derivative energy
identity in the Sobolev energy remark. The spatial pairing is supplied by
whole-line integration by parts on the smooth approximations. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval InnerProductSpace

namespace MajdaGradientBlowup.Proofs.SobolevMollifier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Mollifier (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  smooth : ℕ → H →L[ℝ] H
  spatial : ℕ → H →L[ℝ] H
  contract : ∀ n, ‖smooth n‖ ≤ 1
  approximate : ∀ v, Tendsto (fun n ↦ smooth n v) atTop (𝓝 v)

def commutator (J : Mollifier H) (A Ax : H →L[ℝ] H) (n : ℕ) : H →L[ℝ] H :=
  (A.comp (J.spatial n) - (J.spatial n).comp A) + (J.smooth n).comp Ax

theorem commutator_bound (J : Mollifier H) (A Ax : H →L[ℝ] H) {K : ℝ}
    (hK : ∀ n, ‖A.comp (J.spatial n) - (J.spatial n).comp A‖ ≤ K) (n : ℕ) :
    ‖commutator J A Ax n‖ ≤ K + ‖Ax‖ := by
  apply (norm_add_le _ _).trans
  exact add_le_add (hK n) (((J.smooth n).opNorm_comp_le Ax).trans
    (by simpa using mul_le_mul_of_nonneg_right (J.contract n) (norm_nonneg Ax)))

private theorem vanishes_by_density (L : ℕ → H →L[ℝ] H) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, ‖L n‖ ≤ K) {D : Set H} (hD : Dense D)
    (hzero : ∀ w ∈ D, Tendsto (fun n ↦ L n w) atTop (𝓝 0)) (w : H) :
    Tendsto (fun n ↦ L n w) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let r := ε / (2 * (K+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨v,hv,hvw⟩ := Metric.mem_closure_iff.mp (hD w) r hr
  have hnear : ‖w-v‖ < r := by
    rw [← dist_eq_norm]
    exact hvw
  have ht := Metric.tendsto_nhds.mp (hzero v hv) (ε/2) (by linarith)
  filter_upwards [ht] with n hn
  rw [dist_zero_right] at hn ⊢
  have hl : ‖L n (w-v)‖ ≤ K * r :=
    ((L n).le_opNorm _).trans (mul_le_mul (hb n) hnear.le (norm_nonneg _) hK)
  have hkε : K * r < ε/2 := by
    dsimp [r]
    have hp : 0 < 2 * (K+1) := by positivity
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hp).2
    nlinarith
  have heq : L n w = L n (w-v) + L n v := by rw [map_sub,sub_add_cancel]
  exact (heq ▸ norm_add_le (L n (w-v)) (L n v)).trans_lt (by linarith)

/-- On the dense smooth class the two convolutions can be moved onto the
first derivative. Strong approximation then gives zero, and the uniform
kernel bound extends convergence to every L² vector. -/
theorem commutator_converges (J : Mollifier H) (A Ax : H →L[ℝ] H) {K : ℝ}
    (hK₀ : 0 ≤ K) (hK : ∀ n, ‖A.comp (J.spatial n) - (J.spatial n).comp A‖ ≤ K)
    (hdense : Dense {v : H | ∃ vx : H, ∀ n,
      J.spatial n v = J.smooth n vx ∧
        J.spatial n (A v) = J.smooth n (Ax v + A vx)}) (w : H) :
    Tendsto (fun n ↦ commutator J A Ax n w) atTop (𝓝 0) := by
  apply vanishes_by_density (commutator J A Ax) (add_nonneg hK₀ (norm_nonneg _))
    (commutator_bound J A Ax hK) hdense _ w
  rintro v ⟨vx,hx⟩
  have heq (n : ℕ) : commutator J A Ax n v = A (J.smooth n vx) - J.smooth n (A vx) := by
    simp only [commutator,add_apply,sub_apply,
      ContinuousLinearMap.comp_apply,(hx n).1,(hx n).2,map_add]
    abel
  simpa only [heq,sub_self,Function.comp_apply] using
    (((A.continuous.tendsto vx).comp (J.approximate vx)).sub (J.approximate (A vx)))

private theorem inner_apply_bound (w f : H) (M : H →L[ℝ] H) :
    ‖⟪w, M f⟫_ℝ‖ ≤ ‖M‖ * ‖w‖ * ‖f‖ := by
  calc
    _ ≤ ‖w‖ * ‖M f‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖M‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm f) (norm_nonneg _)
    _ = _ := by ring

section EnergyIdentity

variable {a b : ℝ} {w R : ℝ → H} {A Ax S St Bx : ℝ → H →L[ℝ] H}

def energy (S : ℝ → H →L[ℝ] H) (w : ℝ → H) (t : ℝ) : ℝ := ⟪w t,S t (w t)⟫_ℝ

def energyRhs (S St Bx : ℝ → H →L[ℝ] H) (w R : ℝ → H) (t : ℝ) : ℝ :=
  ⟪w t,(St t + Bx t) (w t)⟫_ℝ - 2 * ⟪w t,S t (R t)⟫_ℝ

theorem smooth_time_energy {z zx f : ℝ → H} {t : ℝ}
    (hs : HasDerivWithinAt S (St t) (Icc a b) t)
    (hz : HasDerivWithinAt z (-(A t (zx t)) - f t) (Icc a b) t)
    (hsym : ∀ x y : H, ⟪x,S t y⟫_ℝ = ⟪y,S t x⟫_ℝ)
    (hibp : 2 * ⟪z t,S t (A t (zx t))⟫_ℝ + ⟪z t,Bx t (z t)⟫_ℝ = 0) :
    HasDerivWithinAt (energy S z) (energyRhs S St Bx z f t) (Icc a b) t := by
  have h := hz.inner ℝ (hs.clm_apply hz)
  apply h.congr_deriv
  rw [hsym (-(A t (zx t)) - f t) (z t)]
  simp only [energyRhs,add_apply,map_sub,map_neg,inner_add_right,
    inner_sub_right,inner_neg_right]
  linarith

/-- Integrate the regularized energy identity before passing to the limit.
The assumptions describe the differentiated equation and the basic spatial
mollifier calculus, and the proof applies the time product rule, FTC, and
dominated convergence to the energies themselves. -/
theorem energy_identity_by_mollification (J : Mollifier H) (hab : a < b)
    (cw : ContinuousOn w (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (cA : ContinuousOn A (Icc a b)) (cAx : ContinuousOn Ax (Icc a b))
    (cS : ContinuousOn S (Icc a b)) (cSt : ContinuousOn St (Icc a b))
    (cBx : ContinuousOn Bx (Icc a b))
    (hS : ∀ t ∈ Icc a b, HasDerivWithinAt S (St t) (Icc a b) t)
    (hSym : ∀ t ∈ Icc a b, ∀ x y : H, ⟪x,S t y⟫_ℝ = ⟪y,S t x⟫_ℝ)
    (hIBP : ∀ n t, t ∈ Icc a b →
      2 * ⟪J.smooth n (w t),S t (A t (J.spatial n (w t)))⟫_ℝ +
      ⟪J.smooth n (w t),Bx t (J.smooth n (w t))⟫_ℝ = 0)
    (hode : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (fun s ↦ J.smooth n (w s))
        (-(J.spatial n (A t (w t))) + J.smooth n (Ax t (w t)) - J.smooth n (R t))
        (Icc a b) t)
    (hKernel : ∃ K ≥ 0, ∀ t ∈ Icc a b, ∀ n,
      ‖(A t).comp (J.spatial n) - (J.spatial n).comp (A t)‖ ≤ K)
    (hDense : ∀ t ∈ Icc a b, Dense {v : H | ∃ vx : H, ∀ n,
      J.spatial n v = J.smooth n vx ∧
        J.spatial n (A t v) = J.smooth n (Ax t v + A t vx)}) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (energy S w) (energyRhs S St Bx w R t) (Icc a b) t := by
  obtain ⟨K,hK,hKbound⟩ := hKernel
  let z (n : ℕ) (t : ℝ) := J.smooth n (w t)
  let c (n : ℕ) (t : ℝ) := commutator J (A t) (Ax t) n (w t)
  let f (n : ℕ) (t : ℝ) := J.smooth n (R t) - c n t
  let g (n : ℕ) := energyRhs S St Bx (z n) (f n)
  let G := energyRhs S St Bx w R
  have cz (n : ℕ) : ContinuousOn (z n) (Icc a b) := (J.smooth n).continuous.comp_continuousOn cw
  have cf (n : ℕ) : ContinuousOn (f n) (Icc a b) := by
    change ContinuousOn
      (fun t ↦ J.smooth n (R t) -
        ((A t (J.spatial n (w t)) - J.spatial n (A t (w t))) +
          J.smooth n (Ax t (w t)))) (Icc a b)
    exact ((J.smooth n).continuous.comp_continuousOn cR).sub
      (((cA.clm_apply ((J.spatial n).continuous.comp_continuousOn cw)).sub
        ((J.spatial n).continuous.comp_continuousOn (cA.clm_apply cw))).add
          ((J.smooth n).continuous.comp_continuousOn (cAx.clm_apply cw)))
  have cg (n : ℕ) : ContinuousOn (g n) (Icc a b) :=
    ((cz n).inner ((cSt.add cBx).clm_apply (cz n))).sub
      (continuousOn_const.mul ((cz n).inner (cS.clm_apply (cf n))))
  have cG : ContinuousOn G (Icc a b) :=
    (cw.inner ((cSt.add cBx).clm_apply cw)).sub (continuousOn_const.mul (cw.inner (cS.clm_apply cR)))
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (energy S (z n)) (g n t) (Icc a b) t := by
    apply smooth_time_energy (A := A) (zx := fun t ↦ J.spatial n (w t)) (hS t ht)
      _ (hSym t ht) (hIBP n t ht)
    apply (hode n t ht).congr_deriv
    simp only [f,c,commutator,add_apply,sub_apply,ContinuousLinearMap.comp_apply]
    abel
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in a..t, g n s) = energy S (z n) t - energy S (z n) a := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (((cz n).inner (cS.clm_apply (cz n))).mono hsub)
    · intro s hs
      exact (hd n s (hsub (Ioo_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (hs.2.trans_le ht.2)))
          (fun _ hy ↦ ⟨hs.1.le.trans hy.1.le,hy.2.le⟩))
    · exact ((cg n).mono hsub).intervalIntegrable_of_Icc ht.1
  have hg (t : ℝ) (ht : t ∈ Icc a b) : Tendsto (fun n ↦ g n t) atTop (𝓝 (G t)) := by
    have hz := J.approximate (w t)
    have hcom := commutator_converges J (A t) (Ax t) hK (hKbound t ht) (hDense t ht) (w t)
    have hf : Tendsto (fun n ↦ f n t) atTop (𝓝 (R t)) := by
      simpa only [f,sub_zero] using (J.approximate (R t)).sub hcom
    exact (hz.inner (((St t + Bx t).continuous.tendsto _).comp hz)).sub
      (tendsto_const_nhds.mul (hz.inner (((S t).continuous.tendsto _).comp hf)))
  let D := fun t ↦ (‖St t‖+‖Bx t‖) * ‖w t‖ * ‖w t‖ +
    2 * (‖S t‖ * ‖w t‖ * (‖R t‖+(K+‖Ax t‖)*‖w t‖))
  have cD : ContinuousOn D (Icc a b) :=
    (((cSt.norm.add cBx.norm).mul cw.norm).mul cw.norm).add
      (continuousOn_const.mul
        ((cS.norm.mul cw.norm).mul (cR.norm.add ((continuousOn_const.add cAx.norm).mul cw.norm))))
  have hdom (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖g n t‖ ≤ D t := by
    have hJ (v : H) : ‖J.smooth n v‖ ≤ ‖v‖ :=
      ((J.smooth n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (J.contract n)
        (norm_nonneg v)).trans_eq (one_mul _))
    have hc : ‖c n t‖ ≤ (K+‖Ax t‖)*‖w t‖ :=
      ((commutator J (A t) (Ax t) n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (commutator_bound J _ _ (hKbound t ht) n) (norm_nonneg _))
    have hz : ‖z n t‖ ≤ ‖w t‖ := hJ _
    have hf : ‖f n t‖ ≤ ‖R t‖+(K+‖Ax t‖)*‖w t‖ :=
      (norm_sub_le _ _).trans (add_le_add (hJ _) hc)
    calc
      ‖g n t‖ ≤ ‖⟪z n t,(St t + Bx t) (z n t)⟫_ℝ‖ +
          2 * ‖⟪z n t,S t (f n t)⟫_ℝ‖ := by
        unfold g energyRhs
        simpa [norm_mul] using norm_sub_le (⟪z n t,(St t + Bx t) (z n t)⟫_ℝ)
          (2 * ⟪z n t,S t (f n t)⟫_ℝ)
      _ ≤ D t := by
        apply add_le_add
        · exact (inner_apply_bound _ _ _).trans
            (mul_le_mul (mul_le_mul (norm_add_le _ _) hz (norm_nonneg _) (by positivity))
              hz (norm_nonneg _) (by positivity))
        · exact mul_le_mul_of_nonneg_left ((inner_apply_bound _ _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) hf
              (norm_nonneg _) (by positivity))) (by norm_num)
  have hlimit (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in a..t, G s) = energy S w t - energy S w a := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hfmeas (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Ioc a t)) :=
      (cg n).mono (Ioc_subset_Icc_self.trans hsub) |>.aestronglyMeasurable measurableSet_Ioc
    have hdomint : Integrable D (volume.restrict (Ioc a t)) :=
      (((cD.mono hsub).intervalIntegrable_of_Icc ht.1).1)
    have heDom (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc a t), ‖g n s‖ ≤ D s :=
      (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun s hs ↦ hdom n s (hsub (Ioc_subset_Icc_self hs)))
    have heLim : ∀ᵐ s ∂volume.restrict (Ioc a t), Tendsto (fun n ↦ g n s) atTop (𝓝 (G s)) :=
      (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun s hs ↦ hg s (hsub (Ioc_subset_Icc_self hs)))
    have hdc := tendsto_integral_of_dominated_convergence D hfmeas hdomint heDom heLim
    simp only [← intervalIntegral.integral_of_le ht.1] at hdc
    have hwlim (s : ℝ) : Tendsto (fun n ↦ energy S (z n) s) atTop (𝓝 (energy S w s)) := by
      have hx := J.approximate (w s)
      exact hx.inner (((S s).continuous.tendsto _).comp hx)
    apply tendsto_nhds_unique hdc
    simpa only [he _ t ht] using (hwlim t).sub (hwlim a)
  intro t ht
  let Gext : ℝ → ℝ := fun s ↦ G (max a (min s b))
  have hClamp : MapsTo (fun s : ℝ ↦ max a (min s b)) univ (Icc a b) :=
    fun s _ ↦ ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have hGc : Continuous Gext := continuousOn_univ.mp
    (cG.comp (by fun_prop) hClamp)
  have heq (s : ℝ) (hs : s ∈ Icc a b) : Gext s = G s := by
    simp [Gext,min_eq_left hs.2,max_eq_right hs.1]
  have htime := intervalIntegral.integral_hasDerivAt_right
    (hGc.intervalIntegrable a t) hGc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hGc.continuousAt
  have hdext := htime.const_add (energy S w a)
  rw [heq t ht] at hdext
  apply hdext.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  rw [intervalIntegral.integral_congr (fun r hr ↦ heq r
    (Icc_subset_Icc_right hs.2 (by simpa [uIcc_of_le hs.1] using hr))),hlimit s hs]
  ring

end EnergyIdentity
end MajdaGradientBlowup.Proofs.SobolevMollifier
