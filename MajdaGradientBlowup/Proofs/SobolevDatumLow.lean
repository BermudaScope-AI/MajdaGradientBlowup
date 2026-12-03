import MajdaGradientBlowup.Proofs.SobolevDatumOrders
import MajdaGradientBlowup.Cutoff

noncomputable section
open Set Filter MeasureTheory MajdaGradientBlowup
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap

namespace MajdaGradientBlowup.Proofs.SobolevDatum

private theorem norm_sq_integral_on_shift {g : ℝ → ℝ} (hg : Continuous g)
    {y K : ℝ} (hb : ∀ x, |g x| ≤ K)
    (hz : ∀ x, x ∉ Icc (y-3) (y+3) → g x=0) : (∫ x, (g x)^2) ≤ 6*K^2 := by
  have hs : ∀ x, x ∉ Icc (y-3) (y+3) → (g x)^2=0 := fun x hx ↦ by simp [hz x hx]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ _ in Icc (y-3) (y+3), K^2 :=
      integral_mono (hg.pow 2).integrableOn_Icc continuous_const.integrableOn_Icc
        (fun x ↦ by
          change (g x)^2 ≤ K^2
          rw [←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith)]; simp only [smul_eq_mul]; ring

private theorem fourier_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    Integrable (complexify g) ∧ MemLp (complexify g) 2 volume ∧
    Integrable (spectralDensityAt 1 g) ∧
    (∫ ξ, spectralDensityAt 1 g ξ) = (∫ x, (g x)^2) +
      ((2*Real.pi)^2)⁻¹ * (∫ x, (deriv g x)^2) := by
  let f := complexify g
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
  have hfc : HasCompactSupport f := hgs.comp_left (g := Complex.ofRealCLM) (by simp)
  let F : 𝓢(ℝ,ℂ) := hfc.toSchwartzMap hf
  let F' : 𝓢(ℝ,ℂ) := hfc.deriv.toSchwartzMap (contDiff_infty_iff_deriv.mp hf).2
  have hi : Integrable f volume := F.integrable
  have hd : ∀ x, deriv f x = ((deriv g x : ℝ) : ℂ) := fun x ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hg.differentiable (by simp) x).hasDerivAt)).deriv
  have hm := Real.fourier_deriv hi (hf.differentiable (by simp)) F'.integrable
  have hD : spectralDensityAt 1 g = (fun ξ : ℝ ↦ ‖𝓕 f ξ‖^2 +
      ((2*Real.pi)^2)⁻¹ * ‖𝓕 (deriv f) ξ‖^2) := by
    funext ξ
    rw [hm]
    simp only [spectralDensityAt,Real.rpow_one,norm_smul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
    norm_num only [Complex.norm_ofNat]
    change (1+ξ^2)*‖𝓕 f ξ‖^2 = _
    field_simp [Real.pi_ne_zero]
    ring_nf
    rw [sq_abs]
    ring
  have h0 : Integrable (fun ξ ↦ ‖𝓕 f ξ‖^2) volume := ((𝓕 F).memLp 2 volume).norm.integrable_sq
  have h1 : Integrable (fun ξ ↦ ‖𝓕 (deriv f) ξ‖^2) volume := ((𝓕 F').memLp 2 volume).norm.integrable_sq
  refine ⟨hi,F.memLp 2 volume, hD ▸ (h0.add (h1.const_mul _)),?_⟩
  rw [hD,integral_add h0 (h1.const_mul _),integral_const_mul]
  have hp := SchwartzMap.integral_norm_sq_fourier F
  have hp' := SchwartzMap.integral_norm_sq_fourier F'
  change (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 at hp
  change (∫ ξ, ‖𝓕 (deriv f) ξ‖^2) = ∫ x, ‖deriv f x‖^2 at hp'
  simp only [hp,hp',f,complexify,hd,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem datum_mem_paper_fourier_H1ul : MemFourierHsul 1 cutoff datum := by
  obtain ⟨A,hA⟩ := Datum.dataClass_datum.2
  let D := 6*A^2 + ((2*Real.pi)^2)⁻¹ * (6*(2*A)^2)
  have dA (x : ℝ) : ‖datum x‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg (deriv datum x))).trans (hA x)
  have dx (x : ℝ) : ‖deriv datum x‖ ≤ A := (le_add_of_nonneg_left (norm_nonneg (datum x))).trans (hA x)
  have loc (y : ℝ) (i : Fin 3) :
      let g := localComponent cutoff datum y i
      Integrable (complexify g) ∧ MemLp (complexify g) 2 volume ∧ Integrable (spectralDensityAt 1 g) ∧
        (∫ ξ, spectralDensityAt 1 g ξ) ≤ D := by
    let f := fun x ↦ datum x i
    let g := localComponent cutoff datum y i
    have hs : ContDiff ℝ ∞ g :=
      (Datum.cutoff_smooth.comp (contDiff_id.sub contDiff_const)).mul (contDiff_pi.mp Datum.smooth_datum i)
    have hcs : HasCompactSupport g := (translated_cutoff_compact y).mul_right
    obtain ⟨hi, hL, hspec, he⟩ := fourier_one hs hcs
    have h1 (x : ℝ) : |f x| ≤ A := (norm_le_pi_norm (datum x) i).trans (dA x)
    have h2 (x : ℝ) : |deriv f x| ≤ A := by
      have dh := (hasDerivAt_pi.mp (Datum.smooth_datum.differentiable (by simp) x).hasDerivAt i).deriv
      change |deriv (fun x ↦ datum x i) x| ≤ A
      rw [dh]
      exact (norm_le_pi_norm (deriv datum x) i).trans (dx x)
    have outside (x : ℝ) (hx : x ∉ Icc (y-3) (y+3)) : g x=0 := by
      have hh : 3 ≤ |x-y| := by
        by_contra! h
        exact hx ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
      simp [g,localComponent,Datum.cutoff_vanishes hh]
    have a := norm_sq_integral_on_shift hs.continuous (fun x ↦
      show |g x| ≤ A from by
        change |cutoff (x-y) * f x| ≤ A
        rw [abs_mul,abs_of_nonneg (Datum.cutoff_bounds _).1]
        exact (mul_le_mul_of_nonneg_right (Datum.cutoff_bounds _).2 (abs_nonneg _)).trans (by simpa using h1 x))
      outside
    have deriv_outside (x : ℝ) (hx : x ∉ Icc (y-3) (y+3)) : deriv g x=0 := by
      have heq : g =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
        exact outside z hz
      rw [heq.deriv_eq,deriv_const]
    have dgb (x : ℝ) : |deriv g x| ≤ 2*A := by
      have dc := (Datum.cutoff_smooth.differentiable (by simp) (x-y)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const y)
      have df := ((contDiff_pi.mp Datum.smooth_datum i).differentiable (by simp) x).hasDerivAt
      have d := (dc.mul df).deriv
      change deriv g x = _ at d
      have de : deriv g x = deriv cutoff (x-y)*f x + cutoff (x-y)*deriv f x := by
        simpa only [Function.comp_apply,id_eq,mul_one,f] using d
      rw [de]
      have hc' := Cutoff.cutoff_deriv_le_one (x-y)
      have hf' := h2 x
      have hh := Datum.cutoff_bounds (x-y)
      have h := abs_add_le (deriv cutoff (x-y) * 1 * f x) (cutoff (x-y)*deriv f x)
      simp only [mul_one, abs_mul, abs_of_nonneg hh.1] at h ⊢
      have a₁ := mul_le_mul_of_nonneg_right hc' (abs_nonneg (f x))
      have a₂ := mul_le_mul_of_nonneg_right hh.2 (abs_nonneg (deriv f x))
      nlinarith only [h,h1 x,h2 x,a₁,a₂]
    have a' := norm_sq_integral_on_shift (hs.continuous_deriv (by simp)) dgb deriv_outside
    refine ⟨hi,hL,hspec,he.le.trans ?_⟩
    exact add_le_add a (mul_le_mul_of_nonneg_left a' (by positivity))
  refine ⟨∑ _ : Fin 3, D,fun y ↦ ⟨fun i ↦ ⟨(loc y i).1,(loc y i).2.1,(loc y i).2.2.1⟩,?_⟩⟩
  exact Finset.sum_le_sum (fun i _ ↦ (loc y i).2.2.2)

theorem datum_mem_paper_fourier_low_order {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    MemFourierHsul s cutoff datum := by
  obtain ⟨B,hB⟩ := datum_mem_paper_fourier_H1ul
  refine ⟨B,fun y ↦ ?_⟩
  obtain ⟨hi,hSum⟩ := hB y
  have hle (i : Fin 3) (ξ : ℝ) :
      spectralDensityAt s (localComponent cutoff datum y i) ξ ≤
        spectralDensityAt 1 (localComponent cutoff datum y i) ξ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ξ]) hs₁)
      (sq_nonneg _)
  have hI (i : Fin 3) : Integrable (spectralDensityAt s (localComponent cutoff datum y i)) := by
    let g := localComponent cutoff datum y i
    have hhat : Continuous (𝓕 (complexify g)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hi i).1
    have hw : Continuous (fun ξ : ℝ ↦ ((1+ξ^2)^s:ℝ)) :=
      (Real.continuous_rpow_const hs₀.le).comp (continuous_const.add (continuous_id.pow 2))
    exact (hi i).2.2.mono_nonneg (hw.mul (hhat.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))
      (Eventually.of_forall (hle i))
  refine ⟨fun i ↦ ⟨(hi i).1,(hi i).2.1,hI i⟩,le_trans ?_ hSum⟩
  exact Finset.sum_le_sum (fun i _ ↦ integral_mono (hI i) (hi i).2.2 (hle i))

end MajdaGradientBlowup.Proofs.SobolevDatum
