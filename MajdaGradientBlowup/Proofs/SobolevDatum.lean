import MajdaGradientBlowup.Datum
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! v10 Proposition 5.6(iv): the fixed datum fails uniformly local H². -/

noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup
open scoped Topology ContDiff Interval BigOperators

namespace MajdaGradientBlowup.Proofs.SobolevDatum

/-- The actual spatially localized component used in the paper's uniformly local norm. -/
def localComponent {m : ℕ} (χ : ℝ → ℝ) (f : ℝ → State m) (y : ℝ) (i : Fin m) (x : ℝ) : ℝ :=
  χ (x - y) * f x i

/-- A distributional first derivative, tested against all smooth compactly supported functions. -/
def WeakDeriv (f g : ℝ → ℝ) : Prop :=
  ∀ test : ℝ → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
    (∫ x, test x * g x) = -(∫ x, deriv test x * f x)

/-- Integer-order uniformly local Sobolev membership with a fixed smooth cutoff. For each
translate, all components and their weak derivatives up to order two lie in L², with one
uniform bound for the sum of their squared L² norms. -/
def MemH2ul {m : ℕ} (χ : ℝ → ℝ) (f : ℝ → State m) : Prop :=
  ∃ B : ℝ, ∀ y : ℝ, ∃ w : Fin m → Fin 3 → ℝ → ℝ,
    (∀ i, w i 0 = localComponent χ f y i) ∧
    (∀ i j, MemLp (w i j) 2 volume) ∧
    (∀ i, WeakDeriv (w i 0) (w i 1) ∧ WeakDeriv (w i 1) (w i 2)) ∧
    ∑ i, ∑ j, (∫ x, (w i j x)^2) ≤ B

private theorem weakDeriv_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    WeakDeriv f (deriv f) := by
  intro u hu huc
  have hd := hf.continuous_deriv (by simp)
  have hud := hu.continuous_deriv (by simp)
  have h₁ : Integrable (u * deriv f) := by
    exact hd.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.continuous huc
  have h₂ : Integrable (deriv u * f) := by
    exact hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hud huc.deriv
  have h₃ : Integrable (u * f) := by
    exact hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hu.continuous huc
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt) h₁ h₂ h₃

private theorem weakDeriv_ae_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : MemLp g 2 volume) (hw : WeakDeriv f g) : g =ᵐ[volume] deriv f := by
  apply ae_eq_of_integral_contDiff_smul_eq (hg.locallyIntegrable (by norm_num))
    (hf.continuous_deriv (by simp)).locallyIntegrable
  intro test ht hc
  calc
    (∫ x, test x • g x) = -(∫ x, deriv test x * f x) := hw test ht hc
    _ = ∫ x, test x • deriv f x := (weakDeriv_of_smooth hf test ht hc).symm

private theorem localized_second_bound {χ : ℝ → ℝ} {m : ℕ} {f : ℝ → State m}
    (hm : MemH2ul χ f) (hsm : ∀ y i, ContDiff ℝ ∞ (localComponent χ f y i)) :
    ∃ B : ℝ, ∀ y i,
      Integrable (fun x ↦ (deriv (deriv (localComponent χ f y i)) x)^2) ∧
      (∫ x, (deriv (deriv (localComponent χ f y i)) x)^2) ≤ B := by
  obtain ⟨B, hB⟩ := hm
  refine ⟨B, fun y i ↦ ?_⟩
  obtain ⟨w, hw₀, hwL, hwD, hsum⟩ := hB y
  let f₀ := localComponent χ f y i
  have hfirst : w i 1 =ᵐ[volume] deriv f₀ := weakDeriv_ae_eq (hsm y i) (hwL i 1)
    (by simpa [hw₀ i, f₀] using (hwD i).1)
  have hsecondWeak : WeakDeriv (deriv f₀) (w i 2) := by
    intro test ht hc
    rw [(hwD i).2 test ht hc]
    congr 1
    apply integral_congr_ae
    filter_upwards [hfirst] with x hx
    rw [hx]
  have hsecond : w i 2 =ᵐ[volume] deriv (deriv f₀) :=
    weakDeriv_ae_eq (contDiff_infty_iff_deriv.mp (hsm y i)).2 (hwL i 2) hsecondWeak
  have hsquare : (fun x ↦ (w i 2 x)^2) =ᵐ[volume] (fun x ↦ (deriv (deriv f₀) x)^2) := by
    filter_upwards [hsecond] with x hx
    rw [hx]
  have nonneg (i : Fin m) (j : Fin 3) : 0 ≤ ∫ x, (w i j x)^2 :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  have hrow : (∫ x, (w i 2 x)^2) ≤ ∑ j, (∫ x, (w i j x)^2) :=
    Finset.single_le_sum (f := fun j : Fin 3 ↦ ∫ x, (w i j x)^2)
      (fun j _ ↦ nonneg i j) (Finset.mem_univ 2)
  have htotal : ∑ j, (∫ x, (w i j x)^2) ≤ ∑ l, ∑ j, (∫ x, (w l j x)^2) :=
    Finset.single_le_sum (f := fun l : Fin m ↦ ∑ j : Fin 3, ∫ x, (w l j x)^2)
      (fun l _ ↦ Finset.sum_nonneg (fun j _ ↦ nonneg l j)) (Finset.mem_univ i)
  refine ⟨(hwL i 2).integrable_sq.congr hsquare, ?_⟩
  rw [← integral_congr_ae hsquare]
  exact (hrow.trans htotal).trans hsum

/-- Full physical period of the third component of the nth packet. -/
def period (k : ℕ) : ℝ := 2 * MajdaGradientBlowup.Datum.shift k

theorem period_pos (k : ℕ) : 0 < period k :=
  mul_pos (by norm_num) (Datum.shift_pos k)

theorem period_limit : Tendsto period atTop (𝓝 0) := by
  change Tendsto (fun k ↦ 2 * Datum.shift k) atTop (𝓝 0)
  simpa only [Pi.mul_apply, mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul Datum.shift_limit

private theorem deriv_component (x : ℝ) :
    deriv (fun y ↦ datum y 2) x = deriv datum x 2 :=
  ((hasDerivAt_pi.1 ((Datum.smooth_datum.differentiable (by simp) x).hasDerivAt)) 2).deriv

theorem second_on_plateau {χ : ℝ → ℝ} {k : ℕ} {x rad : ℝ}
    (hχ : ∀ u, |u| < rad → χ u = 1) (hx : |x - center k| < rad)
    (hs : |scale k * (x-center k)| < 1) :
    deriv (deriv (localComponent χ datum (center k) 2)) x =
      (32 * (scale k)^2 / freqParam k) * Real.sin (scale k * (x-center k) / freqParam k) := by
  have hnear₁ : ∀ᶠ y in 𝓝 x, |y-center k| < rad :=
    (Continuous.continuousAt (by fun_prop : Continuous (fun y : ℝ ↦ |y-center k|))).eventually_lt
      continuousAt_const hx
  have hnear₂ : ∀ᶠ y in 𝓝 x, |scale k * (y-center k)| < 1 :=
    (Continuous.continuousAt (by fun_prop : Continuous (fun y : ℝ ↦
      |scale k * (y-center k)|))).eventually_lt continuousAt_const hs
  have hloc : localComponent χ datum (center k) 2 =ᶠ[𝓝 x] (fun y ↦ datum y 2) := by
    filter_upwards [hnear₁] with y hy
    simp [localComponent, hχ _ hy]
  have hder : deriv (fun y ↦ datum y 2) =ᶠ[𝓝 x]
      (fun y ↦ -32 * scale k * Real.cos (scale k * (y-center k) / freqParam k)) := by
    filter_upwards [hnear₂] with y hy
    exact (deriv_component _).trans (Datum.deriv_datum_third hy)
  have hd : HasDerivAt (fun y : ℝ ↦ scale k*(y-center k)/freqParam k)
      (scale k / freqParam k) x := by
    simpa using (((hasDerivAt_id x).sub_const (center k)).const_mul (scale k)).div_const (freqParam k)
  rw [hloc.deriv.deriv_eq, hder.deriv_eq, (hd.cos.const_mul (-32*scale k)).deriv]
  ring

private theorem sin_sq_full_period (s e c : ℝ) (hs : 0 < s) (he : 0 < e) :
    (∫ x in c..c+2*(Real.pi*e/s),
      ((32*s^2/e)*Real.sin (s*(x-c)/e))^2) = s^3 * (1024*Real.pi) / e := by
  let v := s/e
  have hv : v ≠ 0 := (div_pos hs he).ne'
  have ha : v*c+(-(v*c))=0 := by ring
  have hb : v*(c+2*(Real.pi*e/s))+(-(v*c))=2*Real.pi := by
    dsimp [v]; field_simp; ring
  have changeVars :=
    intervalIntegral.integral_comp_mul_add (a := c) (b := c+2*(Real.pi*e/s))
      (fun z : ℝ ↦ Real.sin z ^ 2) hv (-(v*c))
  rw [ha, hb, integral_sin_sq, Real.sin_two_pi, Real.sin_zero] at changeVars
  calc
    _ = ∫ x in c..c+2*(Real.pi*e/s), (32*s^2/e)^2 * Real.sin (v*x+(-(v*c)))^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show s * (x-c) / e = v*x+(-(v*c)) by dsimp [v]; ring, mul_pow]
    _ = (32*s^2/e)^2 * ∫ x in c..c+2*(Real.pi*e/s), Real.sin (v*x+(-(v*c)))^2 :=
      intervalIntegral.integral_const_mul _ _
    _ = s^3 * (1024*Real.pi) / e := by
      rw [changeVars]
      change _ * ((s/e)⁻¹ * ((0 * Real.cos 0 - 0 * Real.cos (2*Real.pi) + 2*Real.pi - 0)/2)) = _
      field_simp; ring

/-- The exact localized second-derivative mass on one full physical period in (j10). -/
theorem exact_period_mass {χ : ℝ → ℝ} {rad : ℝ} (hχ : ∀ u, |u| < rad → χ u = 1)
    {k : ℕ} (hr : period k < rad) (hp : period k < 1) :
    (∫ x in center k..center k+period k,
      (deriv (deriv (localComponent χ datum (center k) 2)) x)^2)
      = (scale k)^3 * (1024*Real.pi) / freqParam k := by
  have hs := Datum.actual_scale_pos k
  have he := (Scales.actual_frequency k).1
  have hlen : 0 ≤ period k := (period_pos k).le
  refine Eq.trans (intervalIntegral.integral_congr ?_) (sin_sq_full_period _ _ _ hs he)
  intro x hx
  have hle : center k ≤ center k + period k := le_add_of_nonneg_right hlen
  have hx' : x ∈ Icc (center k) (center k+period k) := by simpa [uIcc_of_le hle] using hx
  have hd : 0 ≤ x-center k := by linarith [hx'.1]
  have hdx : x-center k ≤ period k := by linarith [hx'.2]
  dsimp only
  have hχx : |x-center k| < rad := by rw [abs_of_nonneg hd]; exact hdx.trans_lt hr
  have hscaled : |scale k * (x-center k)| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hs.le hd)]
    calc
      _ ≤ 1*(x-center k) := mul_le_mul_of_nonneg_right (Datum.actual_scale_lt_one k).le hd
      _ < 1 := by rw [one_mul]; exact hdx.trans_lt hp
  rw [second_on_plateau hχ hχx hscaled]

/-- The one-period mass rules out any uniform-in-translation bound for the genuine
second-derivative energy of the localized third scalar component. -/
theorem no_uniform_second {χ : ℝ → ℝ} (hflat : χ =ᶠ[𝓝 0] (fun _ ↦ 1)) :
    ¬ ∃ B : ℝ, ∀ y : ℝ,
      Integrable (fun x ↦ (deriv (deriv (localComponent χ datum y 2)) x)^2) ∧
      (∫ x, (deriv (deriv (localComponent χ datum y 2)) x)^2) ≤ B := by
  rintro ⟨B,hB⟩
  obtain ⟨r, hr, hin⟩ := Metric.eventually_nhds_iff.1 hflat
  have hz (u : ℝ) (hu : |u| < r) : χ u = 1 :=
    hin (by simpa only [Real.dist_eq, sub_zero] using hu)
  have wanted := (period_limit.eventually (gt_mem_nhds hr)).and
    (period_limit.eventually (gt_mem_nhds (by norm_num : 0 < (1:ℝ))))
  have hsmall : 0 < 128*Real.pi/(|B|+1) := div_pos (by positivity) (by positivity)
  obtain ⟨k, ⟨h₁,h₂⟩, h₃⟩ := (wanted.and (Datum.freq_limit.eventually (gt_mem_nhds hsmall))).exists
  obtain ⟨hi, hb⟩ := hB (center k)
  have lower := exact_period_mass hz h₁ h₂
  rw [intervalIntegral.integral_of_le (by linarith [period_pos k])] at lower
  have bound := setIntegral_le_integral (s := Ioc (center k) (center k+period k)) hi
    (Eventually.of_forall (fun x ↦ sq_nonneg _))
  rw [lower] at bound
  have hz' := (div_le_iff₀ (Scales.actual_frequency k).1).1 (bound.trans hb)
  have hsc := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) (Datum.actual_scale_half k) 3
  have hP := mul_le_mul_of_nonneg_right hsc (show 0 ≤ 1024 * Real.pi by positivity)
  have hfreq := (lt_div_iff₀ (show 0 < |B|+1 by positivity)).1 h₃
  have hc := mul_le_mul_of_nonneg_right (le_abs_self B) (Scales.actual_frequency k).1.le
  nlinarith only [hz',hP,hfreq,hc,(Scales.actual_frequency k).1]

/-- The uniformly local H² condition of v10 fails already in the third component of the
explicit fixed datum. The cutoff can be any of those allowed by the paper. -/
theorem not_memH2ul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (_hcompact : HasCompactSupport χ) (hflat : χ =ᶠ[𝓝 0] (fun _ ↦ 1)) :
    ¬ MemH2ul χ datum := by
  intro h
  have hsmooth (y : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (localComponent χ datum y i) :=
    (hχ.comp (contDiff_id.sub contDiff_const)).mul (contDiff_pi.1 Datum.smooth_datum i)
  obtain ⟨B, hB⟩ := localized_second_bound h hsmooth
  exact no_uniform_second hflat ⟨B, fun y ↦ hB y 2⟩

end MajdaGradientBlowup.Proofs.SobolevDatum

