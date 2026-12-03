import MajdaGradientBlowup.Geometry
import MajdaGradientBlowup.SpatialC1
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.Gronwall

/-! Compatibility of the characteristic variables with the physical conservation law. -/

noncomputable section
open scoped Topology ContDiff
open MajdaGradientBlowup.Geometry

namespace MajdaGradientBlowup.Compatibility

abbrev TX := ℝ × ℝ
abbrev Scalar := TX → ℝ
abbrev SF := TX → Geometry.State

def d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : TX) (f : TX → E) (z : TX) :=
  fderiv ℝ f z v

abbrev dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : TX → E) :=
  d (1, 0) f
abbrev dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : TX → E) :=
  d (0, 1) f

theorem d_sub {v z : TX} {f g : Scalar}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    d v (f - g) z = d v f z - d v g z := by simp [d, fderiv_sub hf hg]

theorem d_mul {v z : TX} {f g : Scalar}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    d v (f * g) z = f z * d v g z + g z * d v f z := by simp [d, fderiv_mul hf hg]

theorem d_smooth {f : Scalar} {z : TX} (hf : ContDiffAt ℝ 2 f z) (v : TX) :
    DifferentiableAt ℝ (d v f) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const v)

private theorem second_d {f : Scalar} {z : TX} (hf : ContDiffAt ℝ 2 f z) (a b : TX) :
    d a (d b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
  unfold d
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (differentiableAt_const b)]
  simp

theorem d_comm {f : Scalar} {z : TX} (hf : ContDiffAt ℝ 2 f z) (a b : TX) :
    d a (d b f) z = d b (d a f) z := by
  rw [second_d hf, second_d hf]
  exact hf.isSymmSndFDerivAt (by norm_num) a b

theorem char_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TX → E) (z : TX) (c : ℝ) : d (1,c) f z = dt f z + c • dx f z := by
  have e : ((1,c) : TX) = (1,0) + c • ((0,1) : TX) := by ext <;> simp
  unfold d
  rw [e, map_add, map_smul]
  rfl

/-- If the temporal one-form equation holds near a point, its spatial compatibility defect
has a time derivative given by the curl. This lemma uses actual mixed Fréchet derivatives. -/
theorem oneForm_curl {z : TX} {w y a p : Scalar} {c : ℝ}
    (hw : ContDiffAt ℝ 2 w z) (hy : ContDiffAt ℝ 2 y z)
    (ha : DifferentiableAt ℝ a z) (hp : DifferentiableAt ℝ p z)
    (hrow : dt w =ᶠ[𝓝 z] a * dt y - (fun _ ↦ c) * p) :
    dt (dx w - a * dx y - p) z + d (1,c) p z = dx a z * dt y z - dt a z * dx y z := by
  have hwx := d_smooth hw ((0,1) : TX)
  have hyx := d_smooth hy ((0,1) : TX)
  have hyt := d_smooth hy ((1,0) : TX)
  have he := congrArg (fun m : TX →L[ℝ] ℝ ↦ m (0,1)) (hrow.fderiv_eq (𝕜 := ℝ))
  change d (0,1) (d (1,0) w) z = d (0,1) (a * d (1,0) y - (fun _ ↦ c) * p) z at he
  rw [d_sub (ha.mul hyt) ((differentiableAt_const c).mul hp), d_mul ha hyt,
    d_mul (differentiableAt_const c) hp] at he
  have hc : d (0,1) (fun _ : TX ↦ c) z = 0 := by simp [d]
  rw [hc] at he
  unfold dt dx
  rw [d_sub (hwx.sub (ha.mul hyx)) hp, d_sub hwx (ha.mul hyx), d_mul ha hyx, char_decomp p z c]
  rw [d_comm hw, d_comm hy]
  change dx (dt w) z - (a z * dx (dt y) z + dx y z * dt a z) - dt p z +
    (dt p z + c * dx p z) = _
  linarith only [he]

private abbrev pr (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

def wCLM (i : Fin 3) : V →L[ℝ] ℝ :=
  ![(1/2 : ℝ) • (pr 0 - pr 2), pr 2, (-1/2 : ℝ) • (pr 0 + pr 2)] i

def gammaCLM (i : Fin 3) : V →L[ℝ] ℝ := pr 0 - MajdaGradientBlowup.speeds i • pr 1

def prime (i : Fin 3) (g : ℝ) := (if i = 1 then (4 : ℝ) else 0) + Real.tanh g
def second (g : ℝ) := 1 / Real.cosh g ^ 2

private theorem prime_deriv (i : Fin 3) (g : ℝ) : HasDerivAt (prime i) (second g) g := by
  have hT : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have h := ((Real.hasDerivAt_sinh g).div (Real.hasDerivAt_cosh g) (Real.cosh_pos g).ne')
  rw [← hT, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  exact h.const_add _

private theorem d_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (v : TX)
    {Y : TX → E} {z : TX} (hd : DifferentiableAt ℝ Y z) :
    d v (fun z ↦ A (Y z)) z = A (d v Y z) := by
  exact congrArg (fun L : TX →L[ℝ] F ↦ L v) ((A.hasFDerivAt.comp z hd.hasFDerivAt).fderiv)

private theorem chart_smooth : ContDiff ℝ ω Geometry.chart := by
  have hP : ContDiff ℝ ω Geometry.P := Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'
  have hH : ContDiff ℝ ω Geometry.H := (contDiff_const.mul contDiff_id).add hP
  have f (j : Fin 3) : ContDiff ℝ ω fun Y : V ↦ Y j := (pr j).contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((hH.comp (f 0)).add (hP.comp ((f 0).add (f 1)))).add (hP.comp ((f 0).sub (f 1)))
  · exact f 1
  · exact f 2

def wf (Y : SF) (i : Fin 3) : Scalar := fun z ↦ wCLM i (Geometry.chart (Y z))
def yf (Y : SF) : Scalar := fun z ↦ Y z 1
def af (Y : SF) (i : Fin 3) : Scalar := fun z ↦ prime i (gammaCLM i (Y z))

private theorem af_diff {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (i : Fin 3) :
    DifferentiableAt ℝ (af Y i) z :=
  (prime_deriv _ _).differentiableAt.comp z ((gammaCLM i).differentiableAt.comp z hd)

private theorem d_af {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (i : Fin 3) (v : TX) :
    d v (af Y i) z = second (gammaCLM i (Y z)) * gammaCLM i (d v Y z) := by
  have h := (prime_deriv i (gammaCLM i (Y z))).comp_hasFDerivAt
    (f := fun z ↦ gammaCLM i (Y z)) z ((gammaCLM i).hasFDerivAt.comp z hd.hasFDerivAt)
  exact congrArg (fun L : TX →L[ℝ] ℝ ↦ L v) h.fderiv

private theorem d_chart {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (v : TX) :
    d v (Geometry.chart ∘ Y) z = (coeff (Y z)).J.mulVec (d v Y z) := by
  unfold d
  rw [fderiv_comp z (chart_smooth.differentiable (by simp) _) hd,
    ContinuousLinearMap.comp_apply, fderiv_chart]

private theorem d_y {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (v : TX) :
    d v (yf Y) z = d v Y z 1 := d_clm (pr 1) v hd

private theorem d_w {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (i : Fin 3) (v : TX) :
    d v (wf Y i) z = wCLM i ((coeff (Y z)).J.mulVec (d v Y z)) := by
  change d v (fun z ↦ wCLM i ((Geometry.chart ∘ Y) z)) z = _
  rw [d_clm _ _ ((chart_smooth.differentiable (by simp) _).comp z hd), d_chart hd]

private theorem row_algebra (Y W : V) (i : Fin 3) :
    wCLM i ((coeff Y).J.mulVec W) - prime i (gammaCLM i Y) * W 1 =
      (coeff Y).Lhat.mulVec W i := by
  fin_cases i <;>
    simp [wCLM, prime, gammaCLM, MajdaGradientBlowup.speeds, pr, coeff, Coeff.J, Coeff.Lhat, Coeff.r,
      Coeff.s, Coeff.d, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem projected_row {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) (i : Fin 3) (v : TX) :
    d v (wf Y i) z - af Y i z * d v (yf Y) z =
      (coeff (Y z)).Lhat.mulVec (d v Y z) i := by
  rw [d_w hd, d_y hd]
  exact row_algebra (Y z) (d v Y z) i

def actualGradient (Y : SF) (z : TX) : V := (coeff (Y z)).Lhat.mulVec (dx Y z)

def defect (Y p : SF) (z : TX) : V := actualGradient Y z - p z

def coefficient (Y : V) (i : Fin 3) := second (gammaCLM i Y) / (coeff Y).r ^ 2

/-- The time equation of the augmented pointwise system, written in chart coordinates. -/
def TimeEquation (Y p : SF) (z : TX) : Prop :=
  dt Y z = -(coeff (Y z)).Rhat.mulVec (Coeff.speeds.mulVec (p z))

def GradientEquation (Y p : SF) (z : TX) : Prop :=
  ∀ i, d (1, MajdaGradientBlowup.speeds i) (fun z ↦ p z i) z = coefficient (Y z) i * phi (p z)

private theorem projected_time {Y p : SF} {z : TX} (hd : DifferentiableAt ℝ Y z)
    (ht : TimeEquation Y p z) (i : Fin 3) :
    dt (wf Y i) z = af Y i z * dt (yf Y) z - MajdaGradientBlowup.speeds i * p z i := by
  have h := projected_row hd i ((1,0) : TX)
  change dt (wf Y i) z - af Y i z * dt (yf Y) z = (coeff (Y z)).Lhat.mulVec (dt Y z) i at h
  have hr : (coeff (Y z)).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
  rw [ht, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Coeff.left_right _ hr, Matrix.one_mulVec] at h
  have he : Coeff.speeds.mulVec (p z) i = MajdaGradientBlowup.speeds i * p z i := by
    fin_cases i <;> simp [Coeff.speeds, MajdaGradientBlowup.speeds, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  change dt (wf Y i) z - af Y i z * dt (yf Y) z = -(Coeff.speeds.mulVec (p z) i) at h
  rw [he] at h
  linarith

theorem defect_balance {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 2 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) {z : TX} (hz : z ∈ O) (i : Fin 3) :
    dt (fun z ↦ defect Y p z i) z + d (1, MajdaGradientBlowup.speeds i) (fun z ↦ p z i) z =
      second (gammaCLM i (Y z)) *
        (dx Y z 0 * dt Y z 1 - dt Y z 0 * dx Y z 1) := by
  have hs {v} (hv : v ∈ O) : ContDiffAt ℝ 2 Y v :=
    (hY v hv).contDiffAt (ho.mem_nhds hv)
  have hy {v} (hv : v ∈ O) : DifferentiableAt ℝ Y v := (hs hv).differentiableAt (by norm_num)
  have hw : ContDiffAt ℝ 2 (wf Y i) z := (wCLM i).contDiff.contDiffAt.comp z
    ((chart_smooth.of_le (by simp)).contDiffAt.comp z (hs hz))
  have hyf : ContDiffAt ℝ 2 (yf Y) z := (pr 1).contDiff.contDiffAt.comp z (hs hz)
  have hpp : DifferentiableAt ℝ (fun z ↦ p z i) z :=
    (pr i).differentiableAt.comp z ((hp z hz).differentiableAt (ho.mem_nhds hz))
  have hrow : dt (wf Y i) =ᶠ[𝓝 z] af Y i * dt (yf Y) -
      (fun _ ↦ MajdaGradientBlowup.speeds i) * fun z ↦ p z i :=
    Filter.mem_of_superset (ho.mem_nhds hz) fun v hv ↦ projected_time (hy hv) (ht v hv) i
  have he := oneForm_curl hw hyf (af_diff (hy hz) i) hpp hrow
  have hq : (fun v ↦ defect Y p v i) =ᶠ[𝓝 z]
      dx (wf Y i) - af Y i * dx (yf Y) - fun v ↦ p v i := by
    apply Filter.mem_of_superset (ho.mem_nhds hz)
    intro v hv
    change actualGradient Y v i - p v i =
      dx (wf Y i) v - af Y i v * dx (yf Y) v - p v i
    rw [projected_row (hy hv) i (0,1)]
    rfl
  have hdt := congrArg (fun L : TX →L[ℝ] ℝ ↦ L (1,0)) (hq.fderiv_eq (𝕜 := ℝ))
  change dt (fun v ↦ defect Y p v i) z = dt _ z at hdt
  rw [hdt, he]
  unfold dx dt
  rw [d_af (hy hz), d_af (hy hz), d_y (hy hz), d_y (hy hz)]
  simp [gammaCLM, pr]
  ring

private theorem velocity_minor (Y W T p : V)
    (hT : T = -(coeff Y).Rhat.mulVec (Coeff.speeds.mulVec p)) :
    W 0 * T 1 - T 0 * W 1 = phi p / (coeff Y).r ^ 2 +
      ((coeff Y).Rhat.mulVec ((coeff Y).Lhat.mulVec W - p) 0 * T 1 -
        T 0 * (coeff Y).Rhat.mulVec ((coeff Y).Lhat.mulVec W - p) 1) := by
  let k := coeff Y
  have hr : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
  have hl := Coeff.left_right k hr
  have hrl : k.Rhat * k.Lhat = 1 := mul_eq_one_comm.mp hl
  have hVel : T = -k.B.mulVec (k.Rhat.mulVec p) := by
    rw [Matrix.mulVec_mulVec, Coeff.right_eigen k hr, ← Matrix.mulVec_mulVec]
    exact hT
  have hm := pde_jacobian_minor k hr (k.Rhat.mulVec p)
  have hv (i : Fin 3) : -(k.B.mulVec (k.Rhat.mulVec p) i) = T i := congrFun hVel.symm i
  rw [hv, hv, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec] at hm
  change W 0 * T 1 - T 0 * W 1 = phi p / k.r ^ 2 +
    (k.Rhat.mulVec (k.Lhat.mulVec W - p) 0 * T 1 - T 0 * k.Rhat.mulVec (k.Lhat.mulVec W - p) 1)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hrl, Matrix.one_mulVec, ← hm]
  simp only [Pi.sub_apply]
  ring

/-- The spatial compatibility error satisfies a homogeneous linear time equation at fixed x. -/
theorem defect_time_equation {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 2 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    {z : TX} (hz : z ∈ O) (i : Fin 3) :
    dt (fun z ↦ defect Y p z i) z = second (gammaCLM i (Y z)) *
      ((coeff (Y z)).Rhat.mulVec (defect Y p z) 0 * dt Y z 1 -
       dt Y z 0 * (coeff (Y z)).Rhat.mulVec (defect Y p z) 1) := by
  have h := defect_balance ho hY hp ht hz i
  rw [he z hz i, velocity_minor (Y z) (dx Y z) (dt Y z) (p z) (ht z hz)] at h
  change dt (fun v ↦ defect Y p v i) z + coefficient (Y z) i * phi (p z) =
    second (gammaCLM i (Y z)) * (phi (p z) / (coeff (Y z)).r ^ 2 +
      ((coeff (Y z)).Rhat.mulVec (defect Y p z) 0 * dt Y z 1 -
        dt Y z 0 * (coeff (Y z)).Rhat.mulVec (defect Y p z) 1)) at h
  unfold coefficient at h
  linear_combination h

def PhysicalEquation (Y : SF) (z : TX) : Prop :=
  dt (Geometry.chart ∘ Y) z + dx (MajdaGradientBlowup.flux ∘ Geometry.chart ∘ Y) z = 0

private theorem J_injective (Y : V) : Function.Injective (coeff Y).J.mulVec := by
  intro U W e
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [Coeff.J, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e₀ e₁ e₂
  rw [e₁] at e₀
  have hr : (coeff Y).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
  have eu : U 0 = W 0 := mul_left_cancel₀ hr (add_right_cancel e₀)
  ext i
  fin_cases i <;> assumption

/-- The same projected derivative as in the physical variables p = L(U) U_x. -/
theorem projected_physical_gradient {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) :
    (coeff (Y z)).L.mulVec (dx (Geometry.chart ∘ Y) z) = actualGradient Y z := by
  unfold dx actualGradient
  rw [d_chart hd, Matrix.mulVec_mulVec, Coeff.left_chart]

/-- Translation between the zero-speed time equations when the Picard variables are U,p. -/
theorem time_iff_physical {Y p : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) :
    TimeEquation Y p z ↔ dt (Geometry.chart ∘ Y) z =
      -((coeff (Y z)).J * (coeff (Y z)).Rhat).mulVec (Coeff.speeds.mulVec (p z)) := by
  unfold TimeEquation dt
  rw [d_chart hd, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [h, Matrix.mulVec_neg]
  · intro h
    apply J_injective (Y z)
    rw [Matrix.mulVec_neg]
    exact h

theorem physical_iff_chart {Y : SF} {z : TX} (hd : DifferentiableAt ℝ Y z) :
    PhysicalEquation Y z ↔ dt Y z = -(coeff (Y z)).B.mulVec (dx Y z) := by
  have hc := (chart_smooth.differentiable (by simp) _).comp z hd
  have hphys : dx (MajdaGradientBlowup.flux ∘ Geometry.chart ∘ Y) z =
      (coeff (Y z)).fluxJ.mulVec (dx Y z) := by
    change fderiv ℝ (MajdaGradientBlowup.flux ∘ Geometry.chart ∘ Y) z (0,1) = _
    rw [fderiv_comp z (analyticFlux_statement.differentiable (by simp) _) hc,
      ContinuousLinearMap.comp_apply, ← physicalFlux_eq_statement]
    change fderiv ℝ physicalFlux (Geometry.chart (Y z)) (d (0,1) (Geometry.chart ∘ Y) z) = _
    rw [d_chart hd, fderiv_physicalFlux_chart]
  have hr : (coeff (Y z)).r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
  unfold PhysicalEquation dt
  rw [d_chart hd, hphys, ← Coeff.chart_fluxJ _ hr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_left ((J_injective _)
      (h.trans (Matrix.mulVec_zero _).symm))
  · intro h
    rw [h]
    simp

/-- If the augmented time evolution is compatible in space at a point, then the original
physical conservation law holds there. -/
theorem physical_of_compatible {Y p : SF} {z : TX} (hd : DifferentiableAt ℝ Y z)
    (ht : TimeEquation Y p z) (hq : defect Y p z = 0) : PhysicalEquation Y z := by
  apply (physical_iff_chart hd).2
  let k := coeff (Y z)
  have hr : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
  have hrL : k.Rhat * k.Lhat = 1 := mul_eq_one_comm.mp (Coeff.left_right k hr)
  have hq' : k.Lhat.mulVec (dx Y z) = p z := sub_eq_zero.mp hq
  have hx : k.Rhat.mulVec (p z) = dx Y z := by
    rw [← hq', Matrix.mulVec_mulVec, hrL, Matrix.one_mulVec]
  change dt Y z = -k.B.mulVec (dx Y z)
  rw [← hx, Matrix.mulVec_mulVec, Coeff.right_eigen k hr, ← Matrix.mulVec_mulVec]
  exact ht

private theorem actualGradient_diff {O : Set TX} (ho : IsOpen O) {Y : SF}
    (hY : ContDiffOn ℝ 2 Y O) : DifferentiableOn ℝ (actualGradient Y) O := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro i
  have hs {v} (hv : v ∈ O) : ContDiffAt ℝ 2 Y v := (hY v hv).contDiffAt (ho.mem_nhds hv)
  have hw : ContDiffAt ℝ 2 (wf Y i) z := (wCLM i).contDiff.contDiffAt.comp z
    ((chart_smooth.of_le (by simp)).contDiffAt.comp z (hs hz))
  have hyf : ContDiffAt ℝ 2 (yf Y) z := (pr 1).contDiff.contDiffAt.comp z (hs hz)
  have he : (fun v ↦ actualGradient Y v i) =ᶠ[𝓝 z] dx (wf Y i) - af Y i * dx (yf Y) :=
    Filter.mem_of_superset (ho.mem_nhds hz) fun v hv ↦
      (projected_row ((hs hv).differentiableAt (by norm_num)) i (0,1)).symm
  exact ((d_smooth hw (0,1)).sub ((af_diff ((hs hz).differentiableAt (by norm_num)) i).mul
    (d_smooth hyf (0,1)))).congr_of_eventuallyEq he

/-- A genuine physical solution yields both equations of the augmented diagonal system
for its actual projected spatial derivative. The assertion is local on any open spacetime set. -/
theorem augmented_of_physical {O : Set TX} (ho : IsOpen O) {Y : SF} (hY : ContDiffOn ℝ 2 Y O)
    (hP : ∀ z ∈ O, PhysicalEquation Y z) {z : TX} (hz : z ∈ O) :
    TimeEquation Y (actualGradient Y) z ∧ GradientEquation Y (actualGradient Y) z := by
  have hd {v} (hv : v ∈ O) := ((hY v hv).contDiffAt (ho.mem_nhds hv)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have ht (v) (hv : v ∈ O) : TimeEquation Y (actualGradient Y) v := by
    let k := coeff (Y v)
    have hr : k.r ≠ 0 := ne_of_gt (lt_trans zero_lt_one (chart_r_bounds _).1)
    have hrl : k.Rhat * k.Lhat = 1 := mul_eq_one_comm.mp (Coeff.left_right k hr)
    have hx : k.Rhat.mulVec (actualGradient Y v) = dx Y v := by
      change k.Rhat.mulVec (k.Lhat.mulVec _) = _
      rw [Matrix.mulVec_mulVec, hrl, Matrix.one_mulVec]
    have he := (physical_iff_chart (hd hv)).1 (hP v hv)
    change dt Y v = -k.B.mulVec (dx Y v) at he
    rw [← hx, Matrix.mulVec_mulVec, Coeff.right_eigen k hr, ← Matrix.mulVec_mulVec] at he
    exact he
  refine ⟨ht z hz, fun i ↦ ?_⟩
  have hb := defect_balance ho hY (actualGradient_diff ho hY) ht hz i
  rw [velocity_minor (Y z) (dx Y z) (dt Y z) (actualGradient Y z) (ht z hz)] at hb
  have hzD : (fun v ↦ defect Y (actualGradient Y) v i) = 0 := by
    funext v
    simp [defect]
  rw [hzD] at hb
  simp [d, actualGradient, coefficient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] at hb ⊢
  exact hb

private def defectRhs (Y T Q : V) : V := fun i ↦ second (gammaCLM i Y) *
  ((coeff Y).Rhat.mulVec Q 0 * T 1 - T 0 * (coeff Y).Rhat.mulVec Q 1)

private theorem defectRhs_norm (Y T Q : V) :
    ‖defectRhs Y T Q‖ ≤ 6 * ‖T‖ * ‖Q‖ := by
  let k := coeff Y
  have hr : 1 ≤ k.r := (chart_r_bounds Y).1.le
  have hpos : 0 < k.r := by linarith
  have hInv : ‖(1 : ℝ) / k.r‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), div_le_one hpos]
    exact hr
  have hNeg : ‖(-1 : ℝ) / k.r‖ ≤ 1 := by simpa using hInv
  have hentry (i : Fin 3) (hi : i = 0 ∨ i = 1) (j : Fin 3) : ‖k.Rhat i j‖ ≤ 1 := by
    rcases hi with rfl | rfl <;> fin_cases j <;>
      first | exact hInv | exact hNeg | norm_num [Coeff.Rhat]
  have hR (i : Fin 3) (hi : i = 0 ∨ i = 1) : ‖k.Rhat.mulVec Q i‖ ≤ 3 * ‖Q‖ := by
    change ‖∑ j : Fin 3, k.Rhat i j * Q j‖ ≤ _
    calc _ ≤ ∑ j : Fin 3, ‖k.Rhat i j * Q j‖ := norm_sum_le _ _
         _ ≤ ∑ _j : Fin 3, 1 * ‖Q‖ := by
           apply Finset.sum_le_sum
           intro j _
           rw [norm_mul]
           exact mul_le_mul (hentry i hi j) (norm_le_pi_norm Q j) (norm_nonneg _) zero_le_one
         _ = _ := by simp [nsmul_eq_mul]
  have hSec (g : ℝ) : ‖second g‖ ≤ 1 := by
    have hc := Real.one_le_cosh g
    have hsq : 0 < Real.cosh g ^ 2 := sq_pos_of_pos (Real.cosh_pos g)
    rw [second, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsq), div_le_one hsq]
    nlinarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖second (gammaCLM i Y) * (k.Rhat.mulVec Q 0 * T 1 - T 0 * k.Rhat.mulVec Q 1)‖ ≤ _
  rw [norm_mul]
  calc _ ≤ 1 * (‖k.Rhat.mulVec Q 0 * T 1‖ + ‖T 0 * k.Rhat.mulVec Q 1‖) :=
             mul_le_mul (hSec _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
       _ ≤ 1 * ((3 * ‖Q‖) * ‖T‖ + ‖T‖ * (3 * ‖Q‖)) := by
             simp only [one_mul, norm_mul]
             exact add_le_add (mul_le_mul (hR 0 (Or.inl rfl)) (norm_le_pi_norm T 1)
               (norm_nonneg _) (by positivity))
               (mul_le_mul (norm_le_pi_norm T 0) (hR 1 (Or.inr rfl)) (norm_nonneg _) (norm_nonneg _))
       _ = _ := by ring

/-- At a fixed spatial point, zero compatibility defect propagates along the entire time segment.
Only the coefficient bound on that compact segment is used; the domain may be unbounded in space. -/
theorem compatibility_on_segment {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 2 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (a b x : ℝ) (hx : ∀ s ∈ Set.Icc a b, (s,x) ∈ O) (h₀ : defect Y p (a,x) = 0) :
    ∀ s ∈ Set.Icc a b, defect Y p (s,x) = 0 := by
  let q := fun s ↦ defect Y p (s,x)
  let q' := fun s ↦ defectRhs (Y (s,x)) (dt Y (s,x)) (q s)
  have hpq {z} (hz : z ∈ O) : DifferentiableAt ℝ (defect Y p) z :=
    ((actualGradient_diff ho hY z hz).differentiableAt (ho.mem_nhds hz)).sub
      ((hp z hz).differentiableAt (ho.mem_nhds hz))
  have hlin (s) : HasDerivAt (fun t : ℝ ↦ (t,x)) ((1,0) : TX) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have hqd {s} (hs : s ∈ Set.Icc a b) : HasDerivAt q (q' s) s := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := ((pr i).differentiableAt.comp (s,x) (hpq (hx s hs))).hasFDerivAt
    have hcomp := h.comp_hasDerivAt s (hlin s)
    change HasDerivAt (fun t ↦ defect Y p (t,x) i) (q' s i) s
    have htq := defect_time_equation ho hY hp ht he (hx s hs) i
    change dt (fun z ↦ defect Y p z i) (s,x) = q' s i at htq
    rw [← htq]
    exact hcomp
  have hC : ContinuousOn (fun t ↦ dt Y (t,x)) (Set.Icc a b) := by
    intro s hs
    have hy : ContDiffAt ℝ 2 Y (s,x) := (hY _ (hx s hs)).contDiffAt (ho.mem_nhds (hx s hs))
    have hc : ContinuousAt (dt Y) (s,x) := (hy.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (x := (s,x)) (y := ((1,0) : TX)))
    exact (hc.comp (f := fun t : ℝ ↦ (t,x)) (hlin s).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := q) (f' := q') (K := 6 * M)
  · exact fun s hs ↦ (hqd hs).continuousAt.continuousWithinAt
  · exact fun s hs ↦ (hqd (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt
  · exact h₀
  · intro s hs
    exact (defectRhs_norm _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM s (Set.mem_Icc_of_Ico hs)) (by norm_num)) (norm_nonneg _))

/-- A solution of the augmented system with compatible initial data satisfies the actual
conservation law at every point of the time segment. -/
theorem physical_on_segment {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 2 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (a b x : ℝ) (hx : ∀ s ∈ Set.Icc a b, (s,x) ∈ O) (h₀ : actualGradient Y (a,x) = p (a,x)) :
    ∀ s ∈ Set.Icc a b, PhysicalEquation Y (s,x) := by
  have hz : defect Y p (a,x) = 0 := sub_eq_zero.mpr h₀
  intro s hs
  exact physical_of_compatible (((hY _ (hx s hs)).contDiffAt
    (ho.mem_nhds (hx s hs))).differentiableAt (by norm_num)) (ht _ (hx s hs))
    (compatibility_on_segment ho hY hp ht he a b x hx hz s hs)

/-- A mixed derivative along a vertical time line. This only asks for one spatial derivative
of the time velocity and a right time derivative of the spatial gradient. -/
def MixedAt (f : Scalar) (z : TX) : Prop :=
  DifferentiableAt ℝ (fun y ↦ dt f (z.1,y)) z.2 ∧
  HasDerivWithinAt (fun t ↦ dx f (t,z.2)) (deriv (fun y ↦ dt f (z.1,y)) z.2) (Set.Ici z.1) z.1

private theorem timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TX → E} {t x : ℝ} (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s ↦ f (s,x)) (dt f (t,x)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem spaceSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TX → E} {t x : ℝ} (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun y ↦ f (t,y)) (dx f (t,x)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private theorem mixed_defect_deriv {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 1 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (t x : ℝ) (hz : (t,x) ∈ O) (i : Fin 3) (hw : MixedAt (wf Y i) (t,x))
    (hy : MixedAt (yf Y) (t,x)) :
    HasDerivWithinAt (fun s ↦ defect Y p (s,x) i)
      (defectRhs (Y (t,x)) (dt Y (t,x)) (defect Y p (t,x)) i) (Set.Ici t) t := by
  let z : TX := (t,x)
  let w := wf Y i
  let y := yf Y
  let a := af Y i
  let pi : Scalar := fun z ↦ p z i
  let c := MajdaGradientBlowup.speeds i
  have hd {v} (hv : v ∈ O) : DifferentiableAt ℝ Y v :=
    ((hY v hv).contDiffAt (ho.mem_nhds hv)).differentiableAt one_ne_zero
  have ha : DifferentiableAt ℝ a z := af_diff (hd hz) i
  have hpi : DifferentiableAt ℝ pi z := (pr i).differentiableAt.comp z
    ((hp z hz).differentiableAt (ho.mem_nhds hz))
  let dty := deriv (fun v ↦ dt y (t,v)) x
  let dtw := deriv (fun v ↦ dt w (t,v)) x
  have hxrow : (fun v ↦ dt w (t,v)) =ᶠ[𝓝 x]
      (fun v ↦ a (t,v) * dt y (t,v) - c * pi (t,v)) := by
    have hn : ∀ᶠ v in 𝓝 x, (t,v) ∈ O :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := x)).tendsto (ho.mem_nhds hz)
    exact hn.mono fun v hv ↦ projected_time (hd hv) (ht _ hv) i
  have hs := ((spaceSlice ha).mul hy.1.hasDerivAt).sub ((spaceSlice hpi).const_mul c)
  have hdx : dtw = dx a z * dt y z + a z * dty - c * dx pi z := by
    rw [show dtw = deriv (fun v ↦ a (t,v)*dt y (t,v)-c*pi (t,v)) x from hxrow.deriv_eq]
    change deriv (((fun v ↦ a (t,v)) * fun v ↦ dt y (t,v)) - fun v ↦ c * pi (t,v)) x = _
    exact hs.deriv
  have hchar := he z hz i
  rw [char_decomp] at hchar
  change dt pi z + c * dx pi z = coefficient (Y z) i * phi (p z) at hchar
  have hEq : (fun s ↦ defect Y p (s,x) i) =ᶠ[𝓝 t]
      (fun s ↦ dx w (s,x) - a (s,x) * dx y (s,x) - pi (s,x)) := by
    have hn : ∀ᶠ s in 𝓝 t, (s,x) ∈ O :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := t)).tendsto (ho.mem_nhds hz)
    apply hn.mono
    intro s hs
    change actualGradient Y (s,x) i - p (s,x) i = (dx w (s,x) - a (s,x) * dx y (s,x)) - p (s,x) i
    exact congrArg (· - p (s,x) i) (projected_row (hd hs) i (0,1)).symm
  have htime := (hw.2.sub ((timeSlice ha).hasDerivWithinAt.mul hy.2)).sub
    (timeSlice hpi).hasDerivWithinAt
  have htime' : HasDerivWithinAt (fun s ↦ defect Y p (s,x) i)
      (dtw - (dt a z * dx y z + a z * dty) - dt pi z) (Set.Ici t) t := by
    apply htime.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.self_of_nhds
  have hcurl : dx a z * dt y z - dt a z * dx y z = second (gammaCLM i (Y z)) *
      (dx Y z 0 * dt Y z 1 - dt Y z 0 * dx Y z 1) := by
    unfold dx dt
    rw [d_af (hd hz), d_af (hd hz), d_y (hd hz), d_y (hd hz)]
    simp [gammaCLM, pr]
    ring
  have hval : dtw - (dt a z * dx y z + a z * dty) - dt pi z =
      defectRhs (Y z) (dt Y z) (defect Y p z) i := by
    have hminor := velocity_minor (Y z) (dx Y z) (dt Y z) (p z) (ht z hz)
    change _ = phi (p z) / (coeff (Y z)).r ^ 2 +
      ((coeff (Y z)).Rhat.mulVec (defect Y p z) 0 * dt Y z 1 -
        dt Y z 0 * (coeff (Y z)).Rhat.mulVec (defect Y p z) 1) at hminor
    unfold coefficient at hchar
    rw [hminor] at hcurl
    unfold defectRhs
    linear_combination hdx - hchar + hcurl
  rwa [hval] at htime'

private theorem d_contAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TX → E} {z : TX} (hs : ContDiffAt ℝ 1 f z) (v : TX) : ContinuousAt (d v f) z :=
  (hs.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply (continuousAt_const (y := v))

/-- The C¹ reconstruction theorem. Mixed derivatives are required only for the physical linear
coordinates w_i and y, only along the fixed vertical line, and only as right derivatives in time. -/
theorem compatible_on_segment_C1 {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 1 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (a b x : ℝ) (hx : ∀ s ∈ Set.Icc a b, (s,x) ∈ O) (h₀ : actualGradient Y (a,x) = p (a,x))
    (hm : ∀ s ∈ Set.Ico a b, MixedAt (yf Y) (s,x) ∧ ∀ i, MixedAt (wf Y i) (s,x)) :
    ∀ s ∈ Set.Icc a b, defect Y p (s,x) = 0 ∧ PhysicalEquation Y (s,x) := by
  let q := fun s ↦ defect Y p (s,x)
  let q' := fun s ↦ defectRhs (Y (s,x)) (dt Y (s,x)) (q s)
  have hs {z} (hz : z ∈ O) : ContDiffAt ℝ 1 Y z := (hY z hz).contDiffAt (ho.mem_nhds hz)
  have hd {z} (hz : z ∈ O) := (hs hz).differentiableAt one_ne_zero
  have hcont (s : ℝ) : ContinuousAt (fun t : ℝ ↦ (t,x)) s := continuousAt_id.prodMk continuousAt_const
  have hqC : ContinuousOn q (Set.Icc a b) := by
    intro s hmem
    have hz := hx s hmem
    have hf : ContinuousAt (defect Y p) (s,x) := by
      apply continuousAt_pi.mpr
      intro i
      have heq : (fun v ↦ defect Y p v i) =ᶠ[𝓝 (s,x)]
          dx (wf Y i) - af Y i * dx (yf Y) - fun v ↦ p v i :=
        Filter.mem_of_superset (ho.mem_nhds hz) fun v hv ↦
          congrArg (· - p v i) (projected_row (hd hv) i (0,1)).symm
      have hw : ContDiffAt ℝ 1 (wf Y i) (s,x) := (wCLM i).contDiff.contDiffAt.comp (s,x)
        ((chart_smooth.of_le (by simp)).contDiffAt.comp (s,x) (hs hz))
      have hy : ContDiffAt ℝ 1 (yf Y) (s,x) := (pr 1).contDiff.contDiffAt.comp (s,x) (hs hz)
      exact ((d_contAt hw (0,1)).sub ((af_diff (hd hz) i).continuousAt.mul (d_contAt hy (0,1))) |>.sub
        ((continuous_apply i).continuousAt.comp ((hp _ hz).differentiableAt
          (ho.mem_nhds hz)).continuousAt)).congr_of_eventuallyEq heq
    exact (hf.comp (f := fun t : ℝ ↦ (t,x)) (hcont s)).continuousWithinAt
  have hqDer {s} (hmem : s ∈ Set.Ico a b) : HasDerivWithinAt q (q' s) (Set.Ici s) s := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact mixed_defect_deriv ho hY hp ht he s x (hx s (Set.mem_Icc_of_Ico hmem)) i
      ((hm s hmem).2 i) ((hm s hmem).1)
  have hC : ContinuousOn (fun t ↦ dt Y (t,x)) (Set.Icc a b) := by
    intro s hmem
    exact ((d_contAt (hs (hx s hmem)) (1,0)).comp (f := fun t : ℝ ↦ (t,x))
      (hcont s)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have allzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := q) (f' := q')
    (K := 6 * M) hqC (fun s hs ↦ hqDer hs) (show q a = 0 from sub_eq_zero.mpr h₀)
    (fun s hmem ↦ (defectRhs_norm _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM s (Set.mem_Icc_of_Ico hmem)) (by norm_num)) (norm_nonneg _)))
  intro s hmem
  exact ⟨allzero s hmem, physical_of_compatible (hd (hx s hmem)) (ht _ (hx s hmem)) (allzero s hmem)⟩

theorem physical_on_segment_C1 {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 1 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (a b x : ℝ) (hx : ∀ s ∈ Set.Icc a b, (s,x) ∈ O) (h₀ : actualGradient Y (a,x) = p (a,x))
    (hm : ∀ s ∈ Set.Ico a b, MixedAt (yf Y) (s,x) ∧ ∀ i, MixedAt (wf Y i) (s,x)) :
    ∀ s ∈ Set.Icc a b, PhysicalEquation Y (s,x) :=
  fun s hs ↦ (compatible_on_segment_C1 ho hY hp ht he a b x hx h₀ hm s hs).2

open Transport
open scoped ZeroAtInfty

private def evalC₀ (x : ℝ) : C₀(ℝ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
        simpa using BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

def evalValue (x : ℝ) : SpatialC1 →L[ℝ] ℝ :=
  (evalC₀ x).comp ((ContinuousLinearMap.fst ℝ C₀(ℝ, ℝ) C₀(ℝ, ℝ)).comp spatialGraph.subtypeL)

def evalSlope (x : ℝ) : SpatialC1 →L[ℝ] ℝ :=
  (evalC₀ x).comp ((ContinuousLinearMap.snd ℝ C₀(ℝ, ℝ) C₀(ℝ, ℝ)).comp spatialGraph.subtypeL)

@[simp] theorem evalValue_apply (x : ℝ) (u : SpatialC1) : evalValue x u = u.val.1 x := rfl
@[simp] theorem evalSlope_apply (x : ℝ) (u : SpatialC1) : evalSlope x u = u.val.2 x := rfl

private theorem eval_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) {u : ℝ → E} {v : E} {t : ℝ} (h : HasDerivWithinAt u v (Set.Ici t) t) :
    HasDerivWithinAt (fun s ↦ l (u s)) (l v) (Set.Ici t) t :=
  (l.hasFDerivAt (x := u t)).comp_hasDerivWithinAt (f := u) t h

/-- A right derivative in the actual graph of spatial C¹ functions supplies the mixed
derivative needed for the reconstruction theorem. No second spatial derivative occurs. -/
theorem mixedAt_of_profile {O : Set TX} (ho : IsOpen O) {f : Scalar}
    (hf : DifferentiableOn ℝ f O) (u : ℝ → SpatialC1)
    (hrep : ∀ s y, f (s,y) = (u s).val.1 y) (t x : ℝ) (hz : (t,x) ∈ O)
    (v : SpatialC1) (hv : HasDerivWithinAt u v (Set.Ici t) t) : MixedAt f (t,x) := by
  have hd {z} (h : z ∈ O) := (hf _ h).differentiableAt (ho.mem_nhds h)
  have hsp {s y : ℝ} (h : (s,y) ∈ O) : dx f (s,y) = (u s).val.2 y := by
    rw [← (spaceSlice (hd h)).deriv, funext (hrep s)]
    exact ((u s).property y).deriv
  have hvel {y : ℝ} (h : (t,y) ∈ O) : dt f (t,y) = v.val.1 y := by
    have H := eval_right (E := SpatialC1) (evalValue y) (u := u) (v := v) hv
    simp only [evalValue_apply] at H
    have G := (timeSlice (hd h)).hasDerivWithinAt (s := Set.Ici t)
    change HasDerivWithinAt (fun s ↦ f (s,y)) _ _ _ at G
    simp_rw [hrep] at G
    exact (G.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans (H.derivWithin (uniqueDiffWithinAt_Ici t))
  have hn : ∀ᶠ y in 𝓝 x, (t,y) ∈ O :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := x)).tendsto (ho.mem_nhds hz)
  have H : HasDerivAt (fun y ↦ dt f (t,y)) (v.val.2 x) x :=
    (v.property x).congr_of_eventuallyEq (hn.mono fun _ h ↦ hvel h)
  refine ⟨H.differentiableAt, ?_⟩
  change HasDerivWithinAt (fun s ↦ dx f (s,x)) (deriv (fun y ↦ dt f (t,y)) x) (Set.Ici t) t
  rw [H.deriv]
  have hs : ∀ᶠ s in 𝓝 t, (s,x) ∈ O :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := t)).tendsto (ho.mem_nhds hz)
  have heq : (fun s ↦ dx f (s,x)) =ᶠ[𝓝 t] fun s ↦ evalSlope x (u s) :=
    hs.mono fun _ h ↦ (hsp h).trans (evalSlope_apply _ _).symm
  rw [← evalSlope_apply x v]
  exact (eval_right (E := SpatialC1) (evalSlope x) (u := u) (v := v) hv).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

def EvalProfileAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ev : ℝ → E →L[ℝ] ℝ) (f : Scalar) (z : TX) : Prop :=
  ∃ (u : ℝ → E) (v : E), (∀ s y, f (s,y) = ev y (u s)) ∧
    HasDerivWithinAt u v (Set.Ici z.1) z.1

abbrev ProfileAt := EvalProfileAt (E := SpatialC1) evalValue

section ProfileAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ev : ℝ → E →L[ℝ] ℝ}

private theorem profile_sub {f g : Scalar} {z : TX}
    (hf : EvalProfileAt ev f z) (hg : EvalProfileAt ev g z) : EvalProfileAt ev (f-g) z := by
  obtain ⟨u,v,hu,hv⟩ := hf
  obtain ⟨w,r,hw,hr⟩ := hg
  refine ⟨fun s ↦ u s - w s, v-r, ?_, hv.sub hr⟩
  intro s y
  change f (s,y) - g (s,y) = ev y (u s - w s)
  rw [map_sub, hu, hw]

private theorem profile_add {f g : Scalar} {z : TX}
    (hf : EvalProfileAt ev f z) (hg : EvalProfileAt ev g z) : EvalProfileAt ev (f+g) z := by
  obtain ⟨u,v,hu,hv⟩ := hf
  obtain ⟨w,r,hw,hr⟩ := hg
  refine ⟨fun s ↦ u s + w s, v+r, ?_, hv.add hr⟩
  intro s y
  change f (s,y) + g (s,y) = ev y (u s + w s)
  rw [map_add, hu, hw]

private theorem profile_smul {f : Scalar} {z : TX}
    (hf : EvalProfileAt ev f z) (c : ℝ) : EvalProfileAt ev (c • f) z := by
  obtain ⟨u,v,hu,hv⟩ := hf
  refine ⟨fun s ↦ c • u s, c • v, ?_, hv.const_smul c⟩
  intro s y
  change c • f (s,y) = ev y (c • u s)
  rw [map_smul, hu]

end ProfileAlgebra

/-- It suffices for the three *physical* component profiles to have a right time derivative
in SpatialC1. The Grönwall argument then recovers the conservation law on the vertical segment. -/
theorem physical_on_segment_profiles {O : Set TX} (ho : IsOpen O) {Y p : SF}
    (hY : ContDiffOn ℝ 1 Y O) (hp : DifferentiableOn ℝ p O)
    (ht : ∀ z ∈ O, TimeEquation Y p z) (he : ∀ z ∈ O, GradientEquation Y p z)
    (a b x : ℝ) (hx : ∀ s ∈ Set.Icc a b, (s,x) ∈ O) (h₀ : actualGradient Y (a,x) = p (a,x))
    (hprof : ∀ s ∈ Set.Ico a b, ∀ i : Fin 3, ProfileAt (fun z ↦ Geometry.chart (Y z) i) (s,x)) :
    ∀ s ∈ Set.Icc a b, PhysicalEquation Y (s,x) := by
  apply physical_on_segment_C1 ho hY hp ht he a b x hx h₀
  intro s hmem
  have hz := hx s (Set.mem_Icc_of_Ico hmem)
  have hm (f : Scalar) (hf : DifferentiableOn ℝ f O) (h : ProfileAt f (s,x)) : MixedAt f (s,x) := by
    obtain ⟨u,v,hrep,hv⟩ := h
    simp only [evalValue_apply] at hrep
    exact mixedAt_of_profile ho hf u hrep s x hz v hv
  have hy : DifferentiableOn ℝ (yf Y) O := (pr 1).differentiable.comp_differentiableOn
    (hY.differentiableOn one_ne_zero)
  refine ⟨hm (yf Y) hy (hprof s hmem 1), fun i ↦ ?_⟩
  have hw : DifferentiableOn ℝ (wf Y i) O := (wCLM i).differentiable.comp_differentiableOn
    ((chart_smooth.differentiable (by simp)).comp_differentiableOn (hY.differentiableOn one_ne_zero))
  apply hm _ hw
  fin_cases i
  · exact profile_smul (profile_sub (hprof s hmem 0) (hprof s hmem 2)) (1/2)
  · exact hprof s hmem 2
  · exact profile_smul (profile_add (hprof s hmem 0) (hprof s hmem 2)) (-1/2)

end MajdaGradientBlowup.Compatibility
