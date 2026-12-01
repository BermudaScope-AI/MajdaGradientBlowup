import V10.Sobolev69Local
import V10.Sobolev69Comparison
import V10.Sobolev69Mollifier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The standard linear and Sobolev calculus on compact time slabs.
The inputs specify differentiation and convolution of the weak jets and
the tame estimates. The energy identity is derived from them below. -/

noncomputable section
open MajdaLi Set Filter MeasureTheory
open scoped ContDiff Topology Interval InnerProductSpace

namespace V10.PaperRoute

abbrev L2Vector (m : ℕ) := PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume : Measure ℝ))
abbrev L2Operator (m : ℕ) := L2Vector m →L[ℝ] L2Vector m
abbrev StateMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def jetVector {m : ℕ} (J : SobolevJets.JetFamily m) (j : ℕ) (t : ℝ) : L2Vector m :=
  WithLp.toLp 2 (fun i ↦ SobolevJets.lpSliceOfFamily J j i t)

def l2Values {m : ℕ} (f : L2Vector m) (x : ℝ) : State m :=
  fun i ↦ WithLp.ofLp f i x

def L2Represents {m : ℕ} (w : L2Vector m) (v : ℝ → State m) : Prop :=
  ∀ i, (fun x ↦ l2Values w x i) =ᵐ[volume] (fun x ↦ v x i)

theorem jet_represents {m k : ℕ} {u : Field m} {J : SobolevJets.JetFamily m}
    {I : Set ℝ} (h : SobolevJets.WeakJetFamilyOn u J k I) {t : ℝ} (ht : t ∈ I)
    {j : ℕ} (hj : j ≤ k) : L2Represents (jetVector J j t) (J j t) := by
  intro i
  have hm := h.2.1 t ht j hj i
  simpa only [l2Values,jetVector,WithLp.ofLp_toLp,SobolevJets.lpSliceOfFamily,dif_pos hm]
    using hm.coeFn_toLp

theorem jetVector_continuous {m k : ℕ} {J : SobolevJets.JetFamily m} {I : Set ℝ}
    (h : SobolevJets.TimeRegularFamilyOn J k I) {j : ℕ} (hj : j ≤ k) :
    ContinuousOn (jetVector J j) I := by
  exact (PiLp.continuous_toLp _ _).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ h.1 j hj i)

theorem jet_norm_sq {m k : ℕ} {u : Field m} {J : SobolevJets.JetFamily m} {I : Set ℝ}
    (h : SobolevJets.WeakJetFamilyOn u J k I) {t : ℝ} (ht : t ∈ I) {j : ℕ} (hj : j ≤ k) :
    ‖jetVector J j t‖ ^ 2 = ∫ x, euclideanSq (J j t x) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [euclideanSq,jetVector,WithLp.ofLp_toLp]
  rw [integral_finsetSum _ (fun i _ ↦ (h.2.1 t ht j hj i).integrable_sq)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jet_represents h ht hj i] with x hx
  change SobolevJets.lpSliceOfFamily J j i t x = J j t x i at hx
  simp [hx,pow_two]

theorem jet_norm_le {m k : ℕ} {u : Field m} {J : SobolevJets.JetFamily m} {I : Set ℝ}
    (h : SobolevJets.WeakJetFamilyOn u J k I) {t : ℝ} (ht : t ∈ I) {j : ℕ} (hj : j ≤ k) :
    ‖jetVector J j t‖ ≤ normHk J k t := by
  have H : ‖jetVector J j t‖ ^ 2 ≤ normHk J k t ^ 2 := by
    rw [jet_norm_sq h ht hj,square_normHk]
    unfold SobolevJets.squaredNormOfFamily
    exact Finset.single_le_sum (s := Finset.range (k+1))
      (f := fun p ↦ ∫ x, euclideanSq (J p t x))
      (fun p _ ↦ integral_nonneg (fun x ↦ euclideanSq_nonneg (J p t x)))
      (Finset.mem_range.mpr (by omega))
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) H

def matrixSpaceDeriv {m : ℕ} (M : ℝ → StateMatrix m) (x : ℝ) : StateMatrix m :=
  fun i j ↦ deriv (fun y ↦ M y i j) x

def weightTimeDeriv {m : ℕ} (S : CoeffField m) (u : Field m) (t x : ℝ) : StateMatrix m :=
  fun i j ↦ derivWithin (fun s ↦ S (u s x) i j) (Ici 0) t

def spatialSup {m : ℕ} (u : Field m) (t : ℝ) : ℝ := ⨆ x, ‖deriv (u t) x‖
def temporalSup {m : ℕ} (u : Field m) (t : ℝ) : ℝ :=
  ⨆ x, ‖derivWithin (fun s ↦ u s x) (Ici 0) t‖

/-- The usual L² multiplication by a bounded matrix coefficient, stated
through its bilinear integral on arbitrary representatives. -/
def MatrixL2Pairing {m : ℕ} (M : ℝ → StateMatrix m) (P : L2Operator m) : Prop :=
  ∀ (f g : L2Vector m) (v w : ℝ → State m), L2Represents f v → L2Represents g w →
    Integrable (fun x ↦ dotProduct (v x) ((M x).mulVec (w x))) ∧
    ⟪f,P g⟫_ℝ = ∫ x, dotProduct (v x) ((M x).mulVec (w x))

/-- Multiplication in L² expressed on almost-everywhere representatives. -/
def MatrixL2Values {m : ℕ} (M : ℝ → StateMatrix m) (P : L2Operator m) : Prop :=
  ∀ w : L2Vector m, L2Represents (P w) (fun x ↦ (M x).mulVec (l2Values w x))

def scaledKernel (kernel : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ)+1) * kernel (((n : ℝ)+1)*x)

def convolvedValues {m : ℕ} (kernel : ℝ → ℝ) (w : L2Vector m) (x : ℝ) : State m :=
  fun i ↦ ∫ y, kernel (x-y) * l2Values w y i

/-- Standard convolution properties of dilations of a smooth probability
kernel. The derivative operator is convolution with the differentiated kernel. -/
structure SpatialMollifier (m : ℕ) where
  kernel : ℝ → ℝ
  smooth_kernel : ContDiff ℝ ∞ kernel
  compact_kernel : HasCompactSupport kernel
  nonnegative_kernel : ∀ x, 0 ≤ kernel x
  mass : ∫ x, kernel x = 1
  operators : SobolevMollifier.Mollifier (L2Vector m)
  represents : ∀ n w, L2Represents (operators.smooth n w) (convolvedValues (scaledKernel kernel n) w)
  derivative_represents : ∀ n w, L2Represents (operators.spatial n w)
    (convolvedValues (deriv (scaledKernel kernel n)) w)
  derivative : ∀ n (w : L2Vector m) x, HasDerivAt (convolvedValues (scaledKernel kernel n) w)
    (convolvedValues (deriv (scaledKernel kernel n)) w x) x

/-- The commutator from the differentiated equation, interpreted weakly.
The last two terms express integration by parts in A(U) ∂ₓwⱼ. -/
def WeakDifferentiatedForcing {m : ℕ} (A : CoeffField m) (u : Field m)
    (J : SobolevJets.JetFamily m) (j : ℕ) (t : ℝ) (R : L2Vector m) : Prop :=
  ∀ (i : Fin m) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    (∫ x, η x * l2Values R x i) =
      (-1 : ℝ)^j * (∫ x, iteratedDeriv j η x * ((A (u t x)).mulVec (deriv (u t) x)) i) +
      (∫ x, deriv η x * ((A (u t x)).mulVec (J j t x)) i) +
      (∫ x, η x * ((matrixSpaceDeriv (fun y ↦ A (u t y)) x).mulVec (J j t x)) i)

/-- Primitive L² representations and weak test data on a compact slab.
The regularized nonlinear equation and its difference-kernel bound are
constructed from these data, rather than fields of this structure. -/
structure SobolevEnergySlab {m : ℕ} (k : ℕ) (A S : CoeffField m)
    (u : Field m) (J : SobolevJets.JetFamily m) (a b : ℝ) where
  mollifier : SpatialMollifier m
  aOp : ℝ → L2Operator m
  axOp : ℝ → L2Operator m
  sOp : ℝ → L2Operator m
  stOp : ℝ → L2Operator m
  bxOp : ℝ → L2Operator m
  forcing : ℕ → ℝ → L2Vector m
  a_cont : ContinuousOn aOp (Icc a b)
  ax_cont : ContinuousOn axOp (Icc a b)
  s_cont : ContinuousOn sOp (Icc a b)
  st_cont : ContinuousOn stOp (Icc a b)
  bx_cont : ContinuousOn bxOp (Icc a b)
  r_cont : ∀ j ≤ k, ContinuousOn (forcing j) (Icc a b)
  a_pair : ∀ t ∈ Icc a b, MatrixL2Pairing (fun x ↦ A (u t x)) (aOp t)
  ax_pair : ∀ t ∈ Icc a b, MatrixL2Pairing (matrixSpaceDeriv (fun x ↦ A (u t x))) (axOp t)
  s_pair : ∀ t ∈ Icc a b, MatrixL2Pairing (fun x ↦ S (u t x)) (sOp t)
  st_pair : ∀ t ∈ Icc a b, MatrixL2Pairing (weightTimeDeriv S u t) (stOp t)
  flux_pair : ∀ t ∈ Icc a b, MatrixL2Pairing (fun x ↦ S (u t x) * A (u t x))
    ((sOp t).comp (aOp t))
  bx_pair : ∀ t ∈ Icc a b, MatrixL2Pairing
    (matrixSpaceDeriv (fun x ↦ S (u t x) * A (u t x))) (bxOp t)
  s_time : ∀ t ∈ Icc a b, HasDerivWithinAt sOp (stOp t) (Icc a b) t
  weak_forcing : ∀ j ≤ k, ∀ t ∈ Icc a b, WeakDifferentiatedForcing A u J j t (forcing j t)
  value_time_test : ∀ (i : Fin m) (η : ℝ → ℝ),
    ContDiff ℝ ∞ η → HasCompactSupport η → ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun s ↦ ∫ x, η x * u s x i)
      (∫ x, η x * derivWithin (fun s ↦ u s x) (Ici 0) t i) (Icc a b) t
  a_values : ∀ t ∈ Icc a b, MatrixL2Values (fun x ↦ A (u t x)) (aOp t)
  ax_values : ∀ t ∈ Icc a b, MatrixL2Values (matrixSpaceDeriv (fun x ↦ A (u t x))) (axOp t)
  spatial_derivative_bounded : ∃ B ≥ 0, ∀ t ∈ Icc a b, ∀ x, ‖deriv (u t) x‖ ≤ B
  smooth_product_rule : ∀ t ∈ Icc a b, Dense {v : L2Vector m | ∃ vx : L2Vector m, ∀ n,
    mollifier.operators.spatial n v = mollifier.operators.smooth n vx ∧
    mollifier.operators.spatial n (aOp t v) =
      mollifier.operators.smooth n (axOp t v + aOp t vx)}

private theorem symmetric_pair {m : ℕ} {M : StateMatrix m}
    (hM : M.IsSymm) (v w : State m) :
    dotProduct v (M.mulVec w) = dotProduct w (M.mulVec v) := by
  have h := Matrix.dotProduct_transpose_mulVec M v w
  rwa [hM.eq] at h

private theorem spatial_energy_derivative {m : ℕ} {B : ℝ → StateMatrix m}
    {v vx : ℝ → State m} (hB : ∀ x i j, HasDerivAt (fun y ↦ B y i j)
      (matrixSpaceDeriv B x i j) x)
    (hv : ∀ x, HasDerivAt v (vx x) x) (hsym : ∀ x, (B x).IsSymm) (x : ℝ) :
    HasDerivAt (fun y ↦ dotProduct (v y) ((B y).mulVec (v y)))
      (2 * dotProduct (v x) ((B x).mulVec (vx x)) +
        dotProduct (v x) ((matrixSpaceDeriv B x).mulVec (v x))) x := by
  have hd (i : Fin m) : HasDerivAt (fun y ↦ v y i) (vx x i) x :=
    (hasDerivAt_pi.mp (hv x)) i
  have hp (i : Fin m) : HasDerivAt (fun y ↦ (B y).mulVec (v y) i)
      (((matrixSpaceDeriv B x).mulVec (v x)) i + ((B x).mulVec (vx x)) i) x := by
    unfold Matrix.mulVec dotProduct
    simpa only [Finset.sum_add_distrib,add_comm,Pi.mul_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (hB x i j).mul (hd j)))
  have hr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hd i).mul (hp i))
  apply hr.congr_deriv
  simp only [dotProduct,mul_add,Finset.sum_add_distrib] at *
  have hswap := symmetric_pair (hsym x) (vx x) (v x)
  unfold dotProduct at hswap
  linarith

private theorem spatial_ibp_on_mollified {m k : ℕ} {G : Set (State m)} {A S : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {a b : ℝ}
    {Tstar : WithTop ℝ} (hcoef : SymmetricCoefficients G A S)
    (hu : SobolevLifetime G A φ u J k Tstar)
    (hslab : Icc a b ⊆ lifetime Tstar) (P : SobolevEnergySlab k A S u J a b)
    (j n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    2 * ⟪P.mollifier.operators.smooth n (jetVector J j t),
      P.sOp t (P.aOp t (P.mollifier.operators.spatial n (jetVector J j t)))⟫_ℝ +
      ⟪P.mollifier.operators.smooth n (jetVector J j t),
        P.bxOp t (P.mollifier.operators.smooth n (jetVector J j t))⟫_ℝ = 0 := by
  let B : ℝ → StateMatrix m := fun x ↦ S (u t x) * A (u t x)
  let w := jetVector J j t
  let ρ := scaledKernel P.mollifier.kernel n
  let z := convolvedValues ρ w
  let zx := convolvedValues (deriv ρ) w
  have hz := P.mollifier.represents n w
  have hzx := P.mollifier.derivative_represents n w
  have hBsym (x : ℝ) : (B x).IsSymm := (hcoef.2.2.2 _ (hu.2.2.1 t (hslab ht) x).1).2
  have hsp : ContDiffOn ℝ 1 (u t) univ := hu.1.comp
    (show ContDiffOn ℝ 1 (fun x : ℝ ↦ (t,x)) univ by fun_prop)
    (fun _ _ ↦ ⟨hslab ht,trivial⟩)
  have hmap : MapsTo (u t) univ G := fun x _ ↦ (hu.2.2.1 t (hslab ht) x).1
  have hBd (x : ℝ) (i l : Fin m) :
      HasDerivAt (fun y ↦ B y i l) (matrixSpaceDeriv B x i l) x := by
    have hc : ContDiffOn ℝ 1 (fun y ↦ B y i l) univ := by
      simp only [B,Matrix.mul_apply]
      apply ContDiffOn.sum
      intro p _
      exact (((hcoef.2.2.1 i p).of_le (by simp)).comp hsp hmap).mul
        (((hcoef.2.1 p l).of_le (by simp)).comp hsp hmap)
    exact ((contDiffOn_univ.mp hc).differentiable (by simp) x).hasDerivAt
  obtain ⟨henergy,_⟩ := P.flux_pair t ht _ _ z z hz hz
  obtain ⟨hflux,hfluxEq⟩ := P.flux_pair t ht _ _ z zx hz hzx
  obtain ⟨hb,hbEq⟩ := P.bx_pair t ht _ _ z z hz hz
  have htot := integral_eq_zero_of_hasDerivAt_of_integrable
    (spatial_energy_derivative hBd (P.mollifier.derivative n w) hBsym)
    ((hflux.const_mul 2).add hb) henergy
  rw [integral_add (hflux.const_mul 2) hb,integral_const_mul] at htot
  rw [← hfluxEq,← hbEq] at htot
  exact htot

theorem energy_identity_on_slab {m k : ℕ} {G : Set (State m)} {A S : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m} {a b : ℝ}
    {Tstar : WithTop ℝ} (hcoef : SymmetricCoefficients G A S)
    (hu : SobolevLifetime G A φ u J k Tstar) (hab : a < b)
    (hslab : Icc a b ⊆ lifetime Tstar) (P : SobolevEnergySlab k A S u J a b)
    (hode : ∀ j ≤ k, ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (fun s ↦ P.mollifier.operators.smooth n (jetVector J j s))
        (-(P.mollifier.operators.spatial n (P.aOp t (jetVector J j t))) +
          P.mollifier.operators.smooth n (P.axOp t (jetVector J j t)) -
          P.mollifier.operators.smooth n (P.forcing j t)) (Icc a b) t)
    (hKernel : ∃ K ≥ 0, ∀ t ∈ Icc a b, ∀ n,
      ‖(P.aOp t).comp (P.mollifier.operators.spatial n) -
        (P.mollifier.operators.spatial n).comp (P.aOp t)‖ ≤ K)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (SobolevJets.energyWith S u J k)
      (∑ j ∈ Finset.range (k+1), SobolevMollifier.energyRhs P.sOp P.stOp P.bxOp
        (jetVector J j) (P.forcing j) t) (Icc a b) t := by
  have hSym (r : ℝ) (hr : r ∈ Icc a b) (x y : L2Vector m) :
      ⟪x,P.sOp r y⟫_ℝ = ⟪y,P.sOp r x⟫_ℝ := by
    rw [(P.s_pair r hr x y (l2Values x) (l2Values y) (fun _ ↦ Filter.EventuallyEq.rfl)
      (fun _ ↦ Filter.EventuallyEq.rfl)).2,
        (P.s_pair r hr y x (l2Values y) (l2Values x) (fun _ ↦ Filter.EventuallyEq.rfl)
      (fun _ ↦ Filter.EventuallyEq.rfl)).2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ symmetric_pair
      (Matrix.isHermitian_iff_isSymm.mp (hcoef.2.2.2 _ (hu.2.2.1 r (hslab hr) z).1).1.1)
      _ _
  have h (j : ℕ) (hj : j ≤ k) := SobolevMollifier.energy_identity_by_mollification
    P.mollifier.operators hab
    ((jetVector_continuous hu.2.2.2.2 hj).mono hslab) (P.r_cont j hj)
    P.a_cont P.ax_cont P.s_cont P.st_cont P.bx_cont P.s_time hSym
    (fun n r hr ↦ spatial_ibp_on_mollified hcoef hu hslab P j n r hr)
    (hode j hj) hKernel P.smooth_product_rule t ht
  have hs := HasDerivWithinAt.fun_sum (u := Finset.range (k+1))
    (fun j hj ↦ h j (by have := Finset.mem_range.mp hj; omega))
  apply hs.congr_of_mem _ ht
  intro r hr
  unfold SobolevJets.energyWith
  apply Finset.sum_congr rfl
  intro j hj
  have hrep := jet_represents hu.2.2.2.1 (hslab hr)
    (j := j) (by have := Finset.mem_range.mp hj; omega)
  exact ((P.s_pair r hr _ _ (J j r) (J j r) hrep hrep).2).symm

end V10.PaperRoute
