import MajdaGradientBlowup.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

noncomputable section

open scoped BigOperators
open Real

namespace MajdaGradientBlowup.Resonance

def wave : Fin 6 → ℝ := ![1, -2, 1, 3, 0, 3]
def frequency : Fin 6 → ℝ := ![1, 0, -1, 1, 2, -1]
def mode (j : Fin 6) (x t : ℝ) := wave j * x + frequency j * t
def carrier (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def rate (i : Fin 3) (j : Fin 6) := frequency j + speeds i * wave j
def coeff (b : V) : Fin 6 → ℝ :=
  ![b 1*b 2/32, b 0*b 2/8, b 0*b 1/32, b 0*b 1/32, b 0*b 2/8, b 1*b 2/32]

def profile (b : V) (x t : ℝ) : V := fun i ↦ b i * cos (mode (carrier i) x t)
def quadratic (p : V) := p 0*p 1 + 4*p 0*p 2 + p 1*p 2
def corrector (b : V) (x t : ℝ) (i : Fin 3) : ℝ :=
  ∑ j, coeff b j / rate i j * sin (mode j x t)

theorem resonance_iff (i : Fin 3) (j : Fin 6) : rate i j = 0 ↔ j = carrier i := by
  fin_cases i <;> fin_cases j <;> norm_num [rate, speeds, frequency, wave, carrier]

private theorem cos_pair (a b : ℝ) :
    2 * cos a * cos b = cos (a+b) + cos (a-b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem expansion (b : V) (x t : ℝ) :
    quadratic (profile b x t)/16 = ∑ j, coeff b j * cos (mode j x t) := by
  have h12 := cos_pair (x+t) (-(2*x))
  have h13 := cos_pair (x+t) (x-t)
  have h23 := cos_pair (-(2*x)) (x-t)
  rw [show x+t+-(2*x) = -(x-t) by ring, Real.cos_neg,
    show x+t- -(2*x) = 3*x+t by ring] at h12
  rw [show x+t+(x-t) = 2*x by ring, show x+t-(x-t)=2*t by ring] at h13
  rw [show -(2*x)+(x-t) = -(x+t) by ring, Real.cos_neg,
    show -(2*x)-(x-t) = -(3*x-t) by ring, Real.cos_neg] at h23
  simp only [Real.cos_neg] at h12 h23
  simp [quadratic, profile, carrier, coeff, mode, wave, frequency, Fin.sum_univ_succ]
  linear_combination (b 0*b 1/32)*h12 + (b 0*b 2/8)*h13 + (b 1*b 2/32)*h23

theorem mode_shift (i : Fin 3) (j : Fin 6) (x t h : ℝ) :
    mode j (x + speeds i*h) (t+h) = mode j x t + rate i j*h := by
  unfold mode rate
  ring

/-- Exact fast derivative along the characteristic; the only omitted cosine is the envelope term. -/
theorem corrector_fast (b : V) (i : Fin 3) (x t : ℝ) :
    HasDerivAt (fun h ↦ corrector b (x+speeds i*h) (t+h) i)
      (quadratic (profile b x t)/16 - coeff b (carrier i) * cos (mode (carrier i) x t)) 0 := by
  have hj (j : Fin 6) :
      HasDerivAt (fun h : ℝ ↦ coeff b j/rate i j * sin (mode j (x+speeds i*h) (t+h)))
        (if j = carrier i then 0 else coeff b j * cos (mode j x t)) 0 := by
    simp only [mode_shift]
    by_cases hz : rate i j = 0
    · rw [if_pos ((resonance_iff i j).mp hz), hz]
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · rw [if_neg (fun e ↦ hz ((resonance_iff i j).mpr e))]
      have hd := (((hasDerivAt_id (0:ℝ)).const_mul (rate i j)).const_add (mode j x t)).sin
      convert hd.const_mul (coeff b j/rate i j) using 1 <;> first | rfl | (simp; field_simp)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hj j)
  have heq : (∑ j : Fin 6, if j = carrier i then 0 else coeff b j * cos (mode j x t)) =
      quadratic (profile b x t)/16 - coeff b (carrier i)*cos (mode (carrier i) x t) := by
    rw [expansion]
    have hh (j : Fin 6) :
        (if j = carrier i then 0 else coeff b j * cos (mode j x t)) =
        coeff b j * cos (mode j x t) -
          (if j = carrier i then coeff b j * cos (mode j x t) else 0) := by
      by_cases h : j = carrier i <;> simp [h]
    simp_rw [hh, Finset.sum_sub_distrib]
    simp
  rw [← heq]
  exact hsum

def mass : Fin 3 → ℝ := ![16,32,16]
def coeffMass : Fin 6 → ℝ := ![16,32,16,16,32,16]

theorem coeff_bound (b : V) (F : ℝ) (hb : ∀ i, |b i| ≤ mass i * F) (j : Fin 6) :
    |coeff b j| ≤ coeffMass j * F^2 := by
  have hh (i j : Fin 3) : |b i*b j| ≤ (mass i*F)*(mass j*F) :=
    (abs_mul ..).le.trans (mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i)))
  have h12 := hh 0 1
  have h13 := hh 0 2
  have h23 := hh 1 2
  change |b 0*b 1| ≤ 16*F*(32*F) at h12
  change |b 0*b 2| ≤ 16*F*(16*F) at h13
  change |b 1*b 2| ≤ 32*F*(16*F) at h23
  simp only [abs_mul] at h12 h13 h23
  fin_cases j <;> norm_num [coeff, coeffMass, abs_div] <;> nlinarith only [h12, h13, h23]

theorem corrector_bound (b : V) (F : ℝ) (hb : ∀ i, |b i| ≤ mass i * F)
    (x t : ℝ) (i : Fin 3) : |corrector b x t i| ≤ 80*F^2 := by
  calc
    _ ≤ ∑ j : Fin 6, |coeff b j/rate i j * sin (mode j x t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 6, (coeffMass j*F^2)/|rate i j| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_div]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        (div_le_div_of_nonneg_right (coeff_bound b F hb j) (abs_nonneg _))
    _ ≤ _ := by
      fin_cases i <;> norm_num [Fin.sum_univ_succ, rate, coeffMass, frequency, wave, speeds] <;>
        nlinarith [sq_nonneg F]

end MajdaGradientBlowup.Resonance
