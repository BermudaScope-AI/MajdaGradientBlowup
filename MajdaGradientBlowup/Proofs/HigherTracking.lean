import MajdaGradientBlowup.Proofs.Higher
import MajdaGradientBlowup.Resonance

noncomputable section
open Set Filter MajdaGradientBlowup
open scoped Topology ContDiff BigOperators

namespace MajdaGradientBlowup.Proofs.Higher

/-- Actual characteristic gradient under a simultaneous packet rescaling, at a fixed time. -/
theorem q₂_rescale (f : ℝ → V) (s c x : ℝ) :
    q₂ (fun z ↦ f (s*(z-c))) x = s*q₂ f (s*(x-c)) := by
  have hd : deriv (fun z ↦ f (s*(z-c))) x = s • deriv f (s*(x-c)) := by
    calc
      _ = deriv (fun z ↦ f (s*z)) (x-c) := deriv_comp_sub_const _ _ _
      _ = _ := deriv_comp_mul_left _ _ _
  simp only [q₂, hd, Pi.smul_apply, smul_eq_mul]
  ring

theorem q₂_congr {f g : ℝ → V} {x : ℝ} (h : f =ᶠ[𝓝 x] g) : q₂ f x = q₂ g x := by
  simp only [q₂,h.eq_of_nhds,h.deriv_eq]

/-- §§6.8–6.9: transfer the π phase reversal from the actual single packets at their
own internal times. The premises are precisely the earlier near-center assembly identity,
central envelope plateau and leading-profile gradient tracking bound from the manuscript.
The same assembled field occurs throughout all observations. -/
theorem two_point_jump_of_tracking (u : Field 3) (pack amp : ℕ → Field 3)
    (glue : ∀ k t, t ∈ Ico 0 (1:ℝ) → ∀ x, |scale k*(x-center k)| ≤ 1 →
      u t =ᶠ[𝓝 x] (fun z ↦ pack k (scale k*t) (scale k*(z-center k))))
    (track : ∀ k τ, τ ∈ Icc 0 (scale k) → ∀ y,
      ‖(Geometry.coeff (chartState (pack k τ y))).L.mulVec (deriv (pack k τ) y) -
        Resonance.profile (amp k τ y) (y/freqParam k) (τ/freqParam k)‖ ≤ 1)
    (plateau : ∀ k τ, τ ∈ Icc 0 (scale k) → ∀ y, |y| ≤ 1-τ →
      amp k τ y 1 = 32/(1-τ))
    {t : ℝ} (ht : t ∈ Ico 0 (1:ℝ)) :
    ∀ᶠ k : ℕ in atTop, 31 ≤ |q₂ (u t) (center k+delta k) - q₂ (u t) (center k)| := by
  have hyLim : Tendsto (fun k ↦ Real.pi * freqParam k / 2) atTop (𝓝 0) := by
    simpa only [Pi.mul_apply,mul_zero,zero_div] using
      ((tendsto_const_nhds (x := Real.pi)).mul Datum.freq_limit).div_const 2
  filter_upwards [hyLim.eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with k hk
  let sk := scale k
  let τ := sk*t
  let y := Real.pi*freqParam k/2
  have hτ : τ ∈ Icc 0 sk :=
    ⟨mul_nonneg (Datum.actual_scale_pos k).le ht.1,by
      dsimp [τ]; exact mul_le_of_le_one_right (Datum.actual_scale_pos k).le ht.2.le⟩
  have hτt : τ ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Datum.actual_scale_lt_one k).le ht.1
  have hε := (Scales.actual_frequency k).1
  have hy : 0 < y := div_pos (mul_pos Real.pi_pos hε) (by norm_num)
  change y < 1-t at hk
  have hyflat : |y| ≤ 1-τ := by rw [abs_of_pos hy]; linarith only [hk,hτt]
  have hy01 : |y| ≤ 1 := hyflat.trans (by linarith only [hτ.1])
  have hy₀ : |(0:ℝ)| ≤ 1-τ := by rw [abs_zero]; linarith only [hτt, ht.2]
  have hyid : scale k*((center k+delta k)-center k) = y := by
    simp only [add_sub_cancel_left,delta,Datum.shift,y]
    field_simp [(Datum.actual_scale_pos k).ne']
  have phase : -2*(y/freqParam k)=-Real.pi := by dsimp [y]; field_simp
  have profile₀ : Resonance.profile (amp k τ 0) (0/freqParam k) (τ/freqParam k) 1 = 32/(1-τ) := by
    simp [Resonance.profile,Resonance.mode,Resonance.carrier,Resonance.frequency,Resonance.wave,
      plateau k τ hτ 0 hy₀]
  have profile₁ : Resonance.profile (amp k τ y) (y/freqParam k) (τ/freqParam k) 1 =
      -(32/(1-τ)) := by
    simp [Resonance.profile,Resonance.mode,Resonance.carrier,Resonance.frequency,Resonance.wave,
      plateau k τ hτ y hyflat,phase]
  have htrack (z : ℝ) :
      |q₂ (pack k τ) z - Resonance.profile (amp k τ z) (z/freqParam k) (τ/freqParam k) 1| ≤ 1 := by
    rw [q₂_eq_projection]
    exact (norm_le_pi_norm _ (1:Fin 3)).trans (track k τ hτ z)
  have e₀ := htrack 0
  have e₁ := htrack y
  rw [profile₀] at e₀
  rw [profile₁] at e₁
  have hden : 0 < 1-τ := by linarith only [ht.2,hτt]
  have hlow : 32 ≤ 32/(1-τ) := (le_div_iff₀ hden).2 (by linarith only [hτ.1])
  have hdiff : 62 ≤ q₂ (pack k τ) 0 - q₂ (pack k τ) y := by
    linarith only [hlow,(abs_le.1 e₀).1,(abs_le.1 e₁).2]
  have eq0 := (q₂_congr (glue k t ht (center k) (by simp))).trans
      (q₂_rescale (pack k τ) sk (center k) (center k))
  have eq1 := (q₂_congr (glue k t ht (center k+delta k) (by rw [hyid]; exact hy01))).trans
      (q₂_rescale (pack k τ) sk (center k) (center k+delta k))
  simp only [sub_self,mul_zero] at eq0
  change _ = sk * q₂ (pack k τ) (scale k*((center k+delta k)-center k)) at eq1
  rw [hyid] at eq1
  rw [eq0,eq1,abs_sub_comm, ←mul_sub, abs_mul, abs_of_pos (Datum.actual_scale_pos k),
    abs_of_nonneg (by linarith : 0 ≤ q₂ (pack k τ) 0 - q₂ (pack k τ) y)]
  have h := mul_le_mul_of_nonneg_left hdiff (Datum.actual_scale_pos k).le
  nlinarith only [h, Datum.actual_scale_half k]

end MajdaGradientBlowup.Proofs.Higher
