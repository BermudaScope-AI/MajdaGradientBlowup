import V10.Sobolev69CoefficientBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder

/-! Lower-level weak testing, convolution, and kernel bounds. The
differentiated transport equation used by the paper is assembled below. -/

noncomputable section
open MajdaLi Set Filter MeasureTheory
open scoped ContDiff Topology

namespace V10.PaperRoute

def testL2 {m : ℕ} (i : Fin m) (η : ℝ → ℝ) (v : L2Vector m) : ℝ :=
  ∫ x, η x * l2Values v x i

def WeakTransportEvolution {m : ℕ} (I : Set ℝ)
    (w F G : ℝ → L2Vector m) : Prop :=
  ∀ i (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → ∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ testL2 i η (w s))
      (testL2 i (deriv η) (F t) + testL2 i η (G t)) I t

/-- Regularization of a general weak equation wₜ = −∂ₓF + G by a spatial
convolution. This statement has no nonlinear coefficient or energy. -/
def CitedWeakConvolution : Prop :=
  ∀ (m : ℕ) (J : SpatialMollifier m) (a b : ℝ) (w F G : ℝ → L2Vector m),
    a < b → ContinuousOn w (Icc a b) → ContinuousOn F (Icc a b) →
    ContinuousOn G (Icc a b) → WeakTransportEvolution (Icc a b) w F G →
    ∀ n t, t ∈ Icc a b →
    HasDerivWithinAt (fun s ↦ J.operators.smooth n (w s))
      (-(J.operators.spatial n (F t)) + J.operators.smooth n (G t)) (Icc a b) t

private theorem test_of_represents {m : ℕ} {w : L2Vector m} {z : ℝ → State m}
    (h : L2Represents w z) (i : Fin m) (η : ℝ → ℝ) :
    testL2 i η w = ∫ x, η x * z x i := by
  apply integral_congr_ae
  filter_upwards [h i] with x hx
  exact congrArg (fun y ↦ η x * y) hx

private theorem multiplied_represents {m : ℕ} {M : ℝ → StateMatrix m} {P : L2Operator m}
    (h : MatrixL2Values M P) {w : L2Vector m} {z : ℝ → State m}
    (hw : L2Represents w z) : L2Represents (P w) (fun x ↦ (M x).mulVec (z x)) := by
  intro i
  filter_upwards [h w i,ae_all_iff.mpr hw] with x hx hcoord
  simpa only [funext hcoord] using hx

private theorem test_sub {m : ℕ} (i : Fin m) {η : ℝ → ℝ}
    (hη : Continuous η) (hs : HasCompactSupport η) (v w : L2Vector m) :
    testL2 i η (v-w) = testL2 i η v - testL2 i η w := by
  have hh : MemLp η 2 (volume : Measure ℝ) := hη.memLp_of_hasCompactSupport hs
  have hi (z : L2Vector m) : Integrable (fun x ↦ η x * l2Values z x i) := by
    have hz := Lp.memLp (WithLp.ofLp z i : Lp ℝ 2 (volume : Measure ℝ))
    exact hh.integrable_mul hz
  unfold testL2
  rw [← integral_sub (hi v) (hi w)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (WithLp.ofLp v i) (WithLp.ofLp w i)] with x hx
  change η x * (((WithLp.ofLp v i) - (WithLp.ofLp w i)) x) =
    η x * ((WithLp.ofLp v i) x) - η x * ((WithLp.ofLp w i) x)
  rw [show ((WithLp.ofLp v i) - (WithLp.ofLp w i)) x =
      (WithLp.ofLp v i) x - (WithLp.ofLp w i) x from hx,mul_sub]

private theorem weak_jet_iterated_test {m k : ℕ} {u : Field m}
    {J : SobolevJets.JetFamily m} {I : Set ℝ}
    (hJ : SobolevJets.WeakJetFamilyOn u J k I) {t : ℝ} (ht : t ∈ I)
    (i : Fin m) (j : ℕ) (hj : j ≤ k) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    (∫ x, η x * J j t x i) = (-1 : ℝ)^j * ∫ x, iteratedDeriv j η x * u t x i := by
  induction j generalizing η with
  | zero => simp [iteratedDeriv_zero,hJ.1 t ht]
  | succ j ih =>
    rw [hJ.2.2 t ht j (by omega) i η hη hs,
      ih (by omega) (deriv η) (contDiff_infty_iff_deriv.mp hη).2 hs.deriv,
      iteratedDeriv_succ',pow_succ]
    ring

private theorem time_test_from_initial_order {m k : ℕ} {G : Set (State m)}
    {A : CoeffField m} {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m}
    {Tstar : WithTop ℝ} {a b : ℝ} (hu : SobolevLifetime G A φ u J k Tstar)
    (hsub : Icc a b ⊆ lifetime Tstar)
    (hTest : ∀ (i : Fin m) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ x, η x * u s x i)
        (∫ x, η x * derivWithin (fun s ↦ u s x) (Ici 0) t i) (Icc a b) t)
    (i : Fin m) (j : ℕ) (hj : j ≤ k) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ testL2 i η (jetVector J j s))
      (-((-1 : ℝ)^j * ∫ x, iteratedDeriv j η x *
        ((A (u t x)).mulVec (deriv (u t) x)) i)) (Icc a b) t := by
  have hηj : ContDiff ℝ ∞ (iteratedDeriv j η) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hη
    | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp (ih (by omega))).2
  have hsj : HasCompactSupport (iteratedDeriv j η) := by
    clear hηj
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ j ih => rw [iteratedDeriv_succ]; exact (ih (by omega)).deriv
  have hd := hTest i (iteratedDeriv j η) hηj hsj t ht
  have hdt (x : ℝ) :
      derivWithin (fun s ↦ u s x) (Ici 0) t =
        -(A (u t x)).mulVec (deriv (u t) x) :=
    (slice_time_derivative hu (hsub ht) x).derivWithin (uniqueDiffOn_Ici 0 t (hsub ht).1)
  have hr : (∫ x, iteratedDeriv j η x * derivWithin (fun s ↦ u s x) (Ici 0) t i) =
      -(∫ x, iteratedDeriv j η x * ((A (u t x)).mulVec (deriv (u t) x)) i) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x ↦ by dsimp only; rw [hdt]; simp [mul_neg])
  rw [hr] at hd
  have hmul := hd.const_mul ((-1 : ℝ)^j)
  rw [mul_neg] at hmul
  apply hmul.congr_of_mem _ ht
  intro s hst
  rw [test_of_represents (jet_represents hu.2.2.2.1 (hsub hst) hj) i η]
  exact weak_jet_iterated_test hu.2.2.2.1 (hsub hst) i j hj η hη hs

/-- Differentiate the weak jets, insert the physical equation and write
A wₓ = ∂ₓ(A w) − Aₓw before applying the general convolution lemma. -/
theorem regularized_sobolev_jet (hConv : CitedWeakConvolution)
    {m k : ℕ} {G : Set (State m)} {A S : CoeffField m}
    {φ : ℝ → State m} {u : Field m} {J : SobolevJets.JetFamily m}
    {Tstar : WithTop ℝ} {a b : ℝ} (P : SobolevEnergySlab k A S u J a b)
    (hu : SobolevLifetime G A φ u J k Tstar) (hab : a < b)
    (hsub : Icc a b ⊆ lifetime Tstar)
    (hTest : ∀ (i : Fin m) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ x, η x * u s x i)
        (∫ x, η x * derivWithin (fun s ↦ u s x) (Ici 0) t i) (Icc a b) t)
    (hA : ∀ t ∈ Icc a b, MatrixL2Values (fun x ↦ A (u t x)) (P.aOp t))
    (hAx : ∀ t ∈ Icc a b, MatrixL2Values (matrixSpaceDeriv (fun x ↦ A (u t x))) (P.axOp t))
    (j : ℕ) (hj : j ≤ k) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ P.mollifier.operators.smooth n (jetVector J j s))
      (-(P.mollifier.operators.spatial n (P.aOp t (jetVector J j t))) +
        P.mollifier.operators.smooth n (P.axOp t (jetVector J j t)) -
        P.mollifier.operators.smooth n (P.forcing j t)) (Icc a b) t := by
  let w := jetVector J j
  have cw := (jetVector_continuous hu.2.2.2.2 hj).mono hsub
  have hWeak : WeakTransportEvolution (Icc a b) w
      (fun s ↦ P.aOp s (w s)) (fun s ↦ P.axOp s (w s) - P.forcing j s) := by
    intro i η hη hηs s hs
    have hd := time_test_from_initial_order hu hsub hTest i j hj η hη hηs s hs
    apply hd.congr_deriv
    have hw := jet_represents hu.2.2.2.1 (hsub hs) hj
    have ha := multiplied_represents (hA s hs) hw
    have hax := multiplied_represents (hAx s hs) hw
    change _ = testL2 i (deriv η) (P.aOp s (w s)) +
      testL2 i η (P.axOp s (w s) - P.forcing j s)
    rw [test_sub i hη.continuous hηs, test_of_represents ha, test_of_represents hax]
    unfold testL2
    linarith only [P.weak_forcing j hj s hs i η hη hηs]
  have hh := hConv m P.mollifier a b w _ _ hab cw
    (P.a_cont.clm_apply cw) ((P.ax_cont.clm_apply cw).sub (P.r_cont j hj)) hWeak n t ht
  exact hh.congr_deriv (by simp only [Pi.sub_apply,map_sub]; abel)

/-- Representation of a matrix kernel on the componentwise L² classes. -/
def MatrixL2Kernel {m : ℕ} (K : ℝ → ℝ → StateMatrix m) (P : L2Operator m) : Prop :=
  ∀ w, L2Represents (P w) (fun x i ↦ ∫ y, ((K x y).mulVec (l2Values w y)) i)

/-- Linear kernel algebra and the L¹ * L² Young estimate. The kernel norm
inequality is for any integrable translation majorant. -/
structure CitedL2KernelTools : Prop where
  convolution_difference : ∀ (m : ℕ) (J : SpatialMollifier m)
    (M : ℝ → StateMatrix m) (P : L2Operator m),
    MatrixL2Values M P → ∀ n : ℕ, MatrixL2Kernel
      (fun x y i l ↦ deriv (scaledKernel J.kernel n) (x-y) * (M x i l - M y i l))
      (P.comp (J.operators.spatial n) - (J.operators.spatial n).comp P)
  young : ∀ (m : ℕ) (K : ℝ → ℝ → StateMatrix m) (P : L2Operator m),
    MatrixL2Kernel K P → ∀ h : ℝ → ℝ, Integrable h → (∀ x, 0 ≤ h x) →
    (∀ x y i j, |K x y i j| ≤ h (x-y)) → ‖P‖ ≤ (m : ℝ) * ∫ x, h x

private theorem dilated_kernel_moment (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hs : HasCompactSupport ρ) (n : ℕ) :
    Integrable (fun x ↦ |x * deriv (scaledKernel ρ n) x|) ∧
      (∫ x, |x * deriv (scaledKernel ρ n) x|) = ∫ x, |x * deriv ρ x| := by
  let d := (n : ℝ)+1
  let M : ℝ → ℝ := fun x ↦ |x * deriv ρ x|
  have hd : 0 < d := by dsimp [d]; positivity
  have hI : Integrable M := by
    have hc : Continuous (fun x ↦ x * deriv ρ x) :=
      continuous_id.mul (contDiff_infty_iff_deriv.mp hρ).2.continuous
    have hcs : HasCompactSupport ((fun x : ℝ ↦ x) * deriv ρ) := hs.deriv.mul_left
    exact (hc.integrable_of_hasCompactSupport hcs).abs
  have hscale (x : ℝ) : deriv (scaledKernel ρ n) x = d*d*deriv ρ (d*x) := by
    have hdlin : HasDerivAt (fun y : ℝ ↦ d*y) d x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul d
    have hh := ((hρ.differentiable (by simp) (d*x)).hasDerivAt.comp x hdlin).const_mul d
    change HasDerivAt (scaledKernel ρ n) (d*(deriv ρ (d*x)*d)) x at hh
    rw [hh.deriv]
    ring
  have hp : (fun x ↦ |x * deriv (scaledKernel ρ n) x|) = (fun x ↦ d*M (d*x)) := by
    funext x
    rw [hscale,show x*(d*d*deriv ρ (d*x)) = d*((d*x)*deriv ρ (d*x)) by ring,abs_mul,
      abs_of_pos hd]
  rw [hp]
  refine ⟨(hI.comp_mul_left' hd.ne').const_mul d,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left M d,
    abs_of_pos (inv_pos.mpr hd),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

/-- Apply the generic kernel theorem to the actual difference kernel.
The mean-value estimate and the kernel moment give the uniform bound
used in the manuscript's mollifier argument. -/
theorem difference_kernel_bound_from_young (hTools : CitedL2KernelTools)
    {m k : ℕ} {G : Set (State m)} {A S : CoeffField m} {φ : ℝ → State m}
    {u : Field m} {J : SobolevJets.JetFamily m} {Tstar : WithTop ℝ} {a b : ℝ}
    (hcoef : SymmetricCoefficients G A S) (P : SobolevEnergySlab k A S u J a b)
    (hu : SobolevLifetime G A φ u J k Tstar) (hsub : Icc a b ⊆ lifetime Tstar)
    (hA : ∀ t ∈ Icc a b, MatrixL2Values (fun x ↦ A (u t x)) (P.aOp t))
    (hSlope : ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x i j,
      |matrixSpaceDeriv (fun y ↦ A (u t y)) x i j| ≤ L) :
    ∃ K ≥ 0, ∀ t ∈ Icc a b, ∀ n,
      ‖(P.aOp t).comp (P.mollifier.operators.spatial n) -
        (P.mollifier.operators.spatial n).comp (P.aOp t)‖ ≤ K := by
  obtain ⟨L,hL,hLb⟩ := hSlope
  let ρ := P.mollifier.kernel
  refine ⟨(m : ℝ)*(L*∫ x, |x*deriv ρ x|),
    mul_nonneg (by positivity) (mul_nonneg hL (integral_nonneg (fun x ↦ abs_nonneg _))),?_⟩
  intro t ht n
  have hdiff (i j : Fin m) (x : ℝ) : DifferentiableAt ℝ (fun y ↦ A (u t y) i j) x := by
    have hx := (hu.2.2.1 t (hsub ht) x).1
    have hWithin := (hcoef.2.1 i j).differentiableOn (by simp) (u t x) hx
    have hAat := hWithin.differentiableAt (hcoef.1.mem_nhds hx)
    exact hAat.comp x (slice_space_derivative hu (hsub ht) x).differentiableAt
  have hLip (x y : ℝ) (i l : Fin m) : |A (u t x) i l - A (u t y) i l| ≤ L*|x-y| := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ A (u t s) i l) (s := univ)
      (fun s _ ↦ hdiff i l s) (fun s _ ↦ hLb t ht s i l) convex_univ trivial trivial
  let M : ℝ → ℝ := fun x ↦ |x*deriv (scaledKernel ρ n) x|
  have hM := dilated_kernel_moment ρ P.mollifier.smooth_kernel P.mollifier.compact_kernel n
  have hdom (x y : ℝ) (i l : Fin m) :
      |deriv (scaledKernel ρ n) (x-y) * (A (u t x) i l - A (u t y) i l)| ≤ L*M (x-y) := by
    calc
      _ ≤ |deriv (scaledKernel ρ n) (x-y)| * (L * |x-y|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hLip x y i l) (abs_nonneg _)
      _ = L*M (x-y) := by dsimp only [M]; rw [abs_mul]; ring
  have hnorm := hTools.young m _ _ (hTools.convolution_difference m P.mollifier _ _
    (hA t ht) n) (fun x ↦ L*M x) (hM.1.const_mul L)
    (fun x ↦ mul_nonneg hL (abs_nonneg _)) hdom
  simpa only [integral_const_mul,M,hM.2] using hnorm

end V10.PaperRoute
