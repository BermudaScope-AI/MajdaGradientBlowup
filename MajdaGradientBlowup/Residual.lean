import MajdaGradientBlowup.Resonance

noncomputable section

open Real
open scoped BigOperators

namespace MajdaGradientBlowup.Resonance

def pairL : Fin 6 → Fin 3 := ![1,0,0,0,0,1]
def pairR : Fin 6 → Fin 3 := ![2,2,1,1,2,2]
def divisor : Fin 6 → ℝ := ![32,8,32,32,8,32]

theorem coeff_formula (b : V) (j : Fin 6) :
    coeff b j = b (pairL j)*b (pairR j)/divisor j := by fin_cases j <;> rfl

def coeffD (b db : V) (j : Fin 6) : ℝ :=
  (db (pairL j)*b (pairR j) + b (pairL j)*db (pairR j))/divisor j

theorem coeff_hasDerivAt (b : ℝ → V) (db : V)
    (h : ∀ j, HasDerivAt (fun u ↦ b u j) (db j) 0) (j : Fin 6) :
    HasDerivAt (fun u ↦ coeff (b u) j) (coeffD (b 0) db j) 0 := by
  simp only [coeff_formula, coeffD]
  exact ((h _).mul (h _)).div_const _

def slow (i : Fin 3) (b db : V) (x t : ℝ) : ℝ :=
  ∑ j, coeffD b db j / rate i j * sin (mode j x t)

private theorem fastAngleD (ε x t : ℝ) (i : Fin 3) (j : Fin 6) :
    HasDerivAt (fun u ↦ mode j (x + speeds i*u/ε) (t+u/ε)) (rate i j/ε) 0 := by
  have he : (fun u : ℝ ↦ mode j (x + speeds i*u/ε) (t+u/ε)) =
      (fun u ↦ mode j x t + rate i j/ε*u) := by
    funext u
    simp only [mode, rate]
    ring
  rw [he]
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul (rate i j/ε)).const_add (mode j x t))

/-- Derivative on an actual physical characteristic, including slow envelope derivatives. -/
theorem modulated_corrector (b : ℝ → V) (db : V) (hb : ∀ j, HasDerivAt (fun u ↦ b u j) (db j) 0)
    (i : Fin 3) (x t ε : ℝ) (he : ε ≠ 0) :
    HasDerivAt (fun u ↦ ε*corrector (b u) (x+speeds i*u/ε) (t+u/ε) i)
      (ε*slow i (b 0) db x t + quadratic (profile (b 0) x t)/16 -
        coeff (b 0) (carrier i)*cos (mode (carrier i) x t)) 0 := by
  have hterm (j : Fin 6) : HasDerivAt
      (fun u ↦ ε*((coeff (b u) j/rate i j)*sin (mode j (x+speeds i*u/ε) (t+u/ε))))
      (ε*(coeffD (b 0) db j/rate i j*sin (mode j x t)) +
        if j = carrier i then 0 else coeff (b 0) j*cos (mode j x t)) 0 := by
    have hc := (coeff_hasDerivAt b db hb j).div_const (rate i j)
    have h := (hc.mul (fastAngleD ε x t i j).sin).const_mul ε
    convert h using 1 <;> try rfl
    simp only [mul_zero, zero_div, add_zero]
    by_cases hz : j = carrier i
    · subst j
      simp [(resonance_iff i (carrier i)).mpr rfl]
    · have hr : rate i j ≠ 0 := fun h ↦ hz ((resonance_iff i j).mp h)
      simp only [if_neg hz]
      field_simp
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hterm j)
  have heq : (∑ j : Fin 6, if j = carrier i then 0 else coeff (b 0) j*cos (mode j x t)) =
      quadratic (profile (b 0) x t)/16 - coeff (b 0) (carrier i)*cos (mode (carrier i) x t) := by
    rw [expansion]
    have h (j : Fin 6) :
        (if j = carrier i then 0 else coeff (b 0) j*cos (mode j x t)) =
        coeff (b 0) j*cos (mode j x t) -
          (if j = carrier i then coeff (b 0) j*cos (mode j x t) else 0) := by
      by_cases e : j = carrier i <;> simp [e]
    simp_rw [h, Finset.sum_sub_distrib]
    simp
  simpa only [corrector, slow, Finset.sum_add_distrib, ← Finset.mul_sum, heq,
    add_sub_assoc] using hs

theorem quadratic_difference (p q : V) (P A E : ℝ) (hp : ∀ i, |p i| ≤ P)
    (hq : ∀ i, |q i| ≤ A) (he : ∀ i, |p i-q i| ≤ E) :
    |quadratic p-quadratic q| ≤ 6*(P+A)*E := by
  have term (i j : Fin 3) : |p i*p j-q i*q j| ≤ (P+A)*E := by
    rw [show p i*p j-q i*q j=(p i-q i)*p j+q i*(p j-q j) by ring]
    calc
      _ ≤ |(p i-q i)*p j| + |q i*(p j-q j)| := abs_add_le .. 
      _ ≤ E*P+A*E := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (he i) (hp j) (abs_nonneg _) ((abs_nonneg _).trans (he i)))
          (mul_le_mul (hq i) (he j) (abs_nonneg _) ((abs_nonneg _).trans (hq i)))
      _ = _ := by ring
  let e (i j : Fin 3) := p i*p j-q i*q j
  have ht : quadratic p-quadratic q=e 0 1+4*e 0 2+e 1 2 := by unfold quadratic e; ring
  rw [ht]
  calc
    _ ≤ (|e 0 1|+|4*e 0 2|)+|e 1 2| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
    _ ≤ 6*(P+A)*E := by
      rw [abs_mul]
      norm_num
      linarith [term 0 1, term 0 2, term 1 2]

def approximate (b : V) (x t ε : ℝ) : V :=
  fun i ↦ profile b x t i + ε*corrector b x t i

/-- The residual here uses the derivative of the specified approximate profile on the
physical characteristic, not an arbitrary error estimated only after integration. -/
theorem residual_identity (b : ℝ → V) (db : V) (hb : ∀ j, HasDerivAt (fun u ↦ b u j) (db j) 0)
    (i : Fin 3) (henv : db i = coeff (b 0) (carrier i)) (x t ε : ℝ) (he : ε ≠ 0) :
    deriv (fun u ↦ approximate (b u) (x+speeds i*u/ε) (t+u/ε) ε i) 0 -
        quadratic (approximate (b 0) x t ε)/16 =
      ε*slow i (b 0) db x t -
        (quadratic (approximate (b 0) x t ε) - quadratic (profile (b 0) x t))/16 := by
  have hmode (u : ℝ) : mode (carrier i) (x+speeds i*u/ε) (t+u/ε) = mode (carrier i) x t := by
    calc
      _ = mode (carrier i) x t + rate i (carrier i)*(u/ε) := by unfold mode rate; ring
      _ = _ := by rw [(resonance_iff i (carrier i)).mpr rfl]; ring
  have hg : HasDerivAt (fun u ↦ profile (b u) (x+speeds i*u/ε) (t+u/ε) i)
        (db i*cos (mode (carrier i) x t)) 0 := by
    simpa only [profile, hmode] using (hb i).mul_const (cos (mode (carrier i) x t))
  have h := (hg.add (modulated_corrector b db hb i x t ε he)).deriv
  change deriv (fun u ↦ profile (b u) (x+speeds i*u/ε) (t+u/ε) i +
    ε*corrector (b u) (x+speeds i*u/ε) (t+u/ε) i) 0 - _ = _
  rw [show deriv (fun u ↦ profile (b u) (x+speeds i*u/ε) (t+u/ε) i +
        ε*corrector (b u) (x+speeds i*u/ε) (t+u/ε) i) 0 = _ from h, henv]
  ring

theorem coeffD_bound (b db : V) (F : ℝ)
    (hb : ∀ i, |b i| ≤ mass i*F) (hd : ∀ i, |db i| ≤ 3*mass i*F^2) (j : Fin 6) :
    |coeffD b db j| ≤ 6*coeffMass j * F^3 := by
  have ht (i k : Fin 3) :
      |db i*b k + b i*db k| ≤ 6*mass i*mass k*F^3 := by
    calc
      _ ≤ |db i*b k|+|b i*db k| := abs_add_le .. 
      _ ≤ (3*mass i*F^2)*(mass k*F)+(mass i*F)*(3*mass k*F^2) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul (hd i) (hb k) (abs_nonneg _) ((abs_nonneg _).trans (hd i)))
          (mul_le_mul (hb i) (hd k) (abs_nonneg _) ((abs_nonneg _).trans (hb i)))
      _ = _ := by ring
  have h12 := ht 0 1
  have h13 := ht 0 2
  have h23 := ht 1 2
  change _ ≤ 6*16*32*F^3 at h12
  change _ ≤ 6*16*16*F^3 at h13
  change _ ≤ 6*32*16*F^3 at h23
  fin_cases j <;> norm_num [coeffD, pairL, pairR, divisor, coeffMass, abs_div] <;>
    nlinarith only [h12, h13, h23]

theorem slow_bound (b db : V) (F : ℝ) (hF : 0 ≤ F)
    (hb : ∀ i, |b i| ≤ mass i*F) (hd : ∀ i, |db i| ≤ 3*mass i*F^2)
    (x t : ℝ) (i : Fin 3) : |slow i b db x t| ≤ 480*F^3 := by
  calc
    _ ≤ ∑ j : Fin 6, |coeffD b db j/rate i j*sin (mode j x t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 6, (6*coeffMass j*F^3)/|rate i j| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_div]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        (div_le_div_of_nonneg_right (coeffD_bound b db F hb hd j) (abs_nonneg _))
    _ ≤ _ := by
      fin_cases i <;> norm_num [Fin.sum_univ_succ, rate, coeffMass, frequency, wave, speeds] <;>
        nlinarith [pow_nonneg hF 3]

/-- Uniform bound for the residual of the named profile, with the full derivative
on a physical characteristic. No error bound is an input. -/
theorem residual_bound (b : ℝ → V) (db : V) (hb : ∀ j, HasDerivAt (fun u ↦ b u j) (db j) 0)
    (i : Fin 3) (henv : db i = coeff (b 0) (carrier i)) (x t ε F : ℝ)
    (he : 0 < ε) (hF : 0 ≤ F) (hsmall : ε*F ≤ 1)
    (hm : ∀ j, |b 0 j| ≤ mass j*F) (hd : ∀ j, |db j| ≤ 3*mass j*F^2) :
    |deriv (fun u ↦ approximate (b u) (x+speeds i*u/ε) (t+u/ε) ε i) 0 -
      quadratic (approximate (b 0) x t ε)/16| ≤ 4800*ε*F^3 := by
  have hg (j : Fin 3) : |profile (b 0) x t j| ≤ 32*F := by
    have hmass : mass j ≤ 32 := by fin_cases j <;> norm_num [mass]
    exact (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_cos_le_one _)).trans ((hm j).trans (mul_le_mul_of_nonneg_right hmass hF)))
  have hdif (j : Fin 3) : |approximate (b 0) x t ε j-profile (b 0) x t j| ≤ ε*(80*F^2) := by
    simp only [approximate, add_sub_cancel_left, abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (corrector_bound (b 0) F hm x t j) he.le
  have ha (j : Fin 3) : |approximate (b 0) x t ε j| ≤ 32*F+ε*(80*F^2) := by
    calc _ ≤ |profile (b 0) x t j|+|ε*corrector (b 0) x t j| := abs_add_le .. 
         _ ≤ _ := add_le_add (hg j) (by simpa [approximate] using hdif j)
  have hquad := quadratic_difference (approximate (b 0) x t ε) (profile (b 0) x t)
    _ _ _ ha hg hdif
  rw [residual_identity b db hb i henv x t ε he.ne']
  calc _ ≤ |ε*slow i (b 0) db x t|+
      |(quadratic (approximate (b 0) x t ε)-quadratic (profile (b 0) x t))/16| :=
          by
            simpa only [sub_eq_add_neg, abs_neg] using
              (abs_add_le (ε*slow i (b 0) db x t)
                (-((quadratic (approximate (b 0) x t ε)-quadratic (profile (b 0) x t))/16)))
       _ ≤ ε*(480*F^3) + (6*((32*F+ε*(80*F^2))+32*F)*(ε*(80*F^2)))/16 := by
          rw [abs_mul, abs_of_pos he, abs_div, abs_of_pos (by norm_num : (0:ℝ)<16)]
          exact add_le_add (mul_le_mul_of_nonneg_left (slow_bound (b 0) db F hF hm hd x t i)
            he.le) (div_le_div_of_nonneg_right hquad (by norm_num))
       _ = 2400*ε*F^3+2400*ε^2*F^4 := by ring
       _ ≤ _ := by
         have h := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 2400*ε*F^3)
         linarith only [h]

end MajdaGradientBlowup.Resonance
