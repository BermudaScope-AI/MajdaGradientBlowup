import MajdaGradientBlowup.GlobalJets
import MajdaGradientBlowup.Compatibility
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Metric Filter
open scoped ZeroAtInfty Topology ContDiff

noncomputable section

namespace MajdaGradientBlowup.Transport

/-- Embed genuine compactly supported C¹ data and its actual derivative in the profile space. -/
def initialProfile (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : SpatialC1 :=
  ⟨(⟨⟨f, hf.continuous⟩, hs.is_zero_at_infty⟩,
    ⟨⟨deriv f, hf.continuous_deriv_one⟩, hs.deriv.is_zero_at_infty⟩),
    fun x ↦ (hf.differentiable (by norm_num) x).hasDerivAt⟩

def ballCut {m} (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : State m) :=
  ⟨r, r+1, hr, by linarith⟩

def cutSource {m} (f : State m → State m) (r : ℝ) (hr : 0 < r) (z : State m) :=
  ballCut r hr z • f z

theorem cutSource_agrees {m} (f : State m → State m) (r : ℝ) (hr : 0 < r) {z : State m}
    (hz : ‖z‖ ≤ r) : cutSource f r hr z = f z := by
  unfold cutSource
  rw [(ballCut (m := m) r hr).one_of_mem_closedBall
    (mem_closedBall.mpr ((dist_zero_right z).le.trans hz)), one_smul]

theorem cutSource_smooth {m} {f : State m → State m} (hf : ContDiff ℝ 2 f) (r : ℝ)
    (hr : 0 < r) : ContDiff ℝ 2 (cutSource f r hr) :=
  (ballCut (m := m) r hr).contDiff.smul hf

theorem cutSource_support {m} (f : State m → State m) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (cutSource f r hr) := (ballCut r hr).hasCompactSupport.smul_right

/-- Unconditional finite-horizon existence for the truncated source in the comoving C¹ space. -/
theorem cutSource_evolution {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (hz : f 0 = 0) (r : ℝ) (hr : 0 < r) (v₀ : JetSpace m) (S : ℝ) (hS : 0 < S) :
    ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧ ∀ t ∈ Icc 0 S,
      HasDerivWithinAt v
        (jetRhs c (cutSource f r hr) (cutSource_smooth hf r hr)
          (by simp [cutSource, hz]) t (v t)) (Icc 0 S) t :=
  compact_source_comoving c (cutSource_smooth hf r hr) _ (cutSource_support f r hr) v₀ S hS

theorem cutSource_open_evolution {m} (c : State m) {f : State m → State m} (hf : ContDiff ℝ 2 f)
    (hz : f 0 = 0) (r : ℝ) (hr : 0 < r) (v₀ : JetSpace m) (S : ℝ) (hS : 0 < S) :
    ∃ a : ℝ, a < 0 ∧ ∃ v : ℝ → JetSpace m, v 0 = v₀ ∧ ∀ t ∈ Ioo a (S+1),
      HasDerivAt v (jetRhs c (cutSource f r hr) (cutSource_smooth hf r hr)
        (by simp [cutSource, hz]) t (v t)) t :=
  compact_source_open c (cutSource_smooth hf r hr) _ (cutSource_support f r hr) v₀ S hS

end MajdaGradientBlowup.Transport

namespace MajdaGradientBlowup.Drivers

def Ypart (q : State 6) : V := ![q 0, q 1, q 2]
def ppart (q : State 6) : V := ![q 3, q 4, q 5]

def familySpeed : State 6 := ![0,0,0,-1,0,1]

/-- The three zero-speed rows are precisely Y_t = -Rhat diag(lambda) p. -/
def augmented (q : State 6) : State 6 :=
  let Y := Ypart q
  let p := ppart q
  let k := Geometry.coeff Y
  let yt := -k.Rhat.mulVec (Geometry.Coeff.speeds.mulVec p)
  ![yt 0, yt 1, yt 2, Compatibility.coefficient Y 0 * Geometry.phi p,
    Compatibility.coefficient Y 1 * Geometry.phi p, Compatibility.coefficient Y 2 * Geometry.phi p]

def envelope (b : V) : V := ![b 1*b 2/32, b 0*b 2/8, b 0*b 1/32]

theorem envelope_smooth : ContDiff ℝ ∞ envelope := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [envelope] <;> fun_prop

@[simp] theorem envelope_zero : envelope 0 = 0 := by
  ext i; fin_cases i <;> simp [envelope]

@[simp] theorem augmented_zero : augmented 0 = 0 := by
  ext i
  fin_cases i <;> simp [augmented, ppart, Ypart, Geometry.phi, Geometry.Coeff.speeds,
    Geometry.Coeff.Rhat]

theorem Ypart_smooth : ContDiff ℝ ω Ypart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Ypart] <;> fun_prop

theorem ppart_smooth : ContDiff ℝ ω ppart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [ppart] <;> fun_prop

theorem coefficient_smooth (i : Fin 3) : ContDiff ℝ ω (fun Y ↦ Compatibility.coefficient Y i) := by
  have ha := Geometry.coeff_entry_analytic
  have hr : ContDiff ℝ ω (fun Y ↦ (Geometry.coeff Y).r) := ha.1.add (ha.2.1.add ha.2.2)
  have hc := (Real.contDiff_cosh (n := ω)).comp (Compatibility.gammaCLM i).contDiff
  have hn (Y : V) := (lt_trans zero_lt_one (Geometry.chart_r_bounds Y).1).ne'
  have hs : ContDiff ℝ ω (fun Y : V ↦ Compatibility.second (Compatibility.gammaCLM i Y)) :=
    (contDiff_const (c := (1:ℝ))).div (hc.pow 2)
      (fun Y ↦ pow_ne_zero _ (Real.cosh_pos ((Compatibility.gammaCLM i) Y)).ne')
  exact hs.div (hr.pow 2) (fun Y ↦ pow_ne_zero _ (hn Y))

theorem augmented_smooth : ContDiff ℝ ω augmented := by
  have hp (l : Fin 3) := contDiff_pi.mp ppart_smooth l
  have hD (j : Fin 3) : ContDiff ℝ ω
      (fun q : State 6 ↦ Geometry.Coeff.speeds.mulVec (ppart q) j) :=
    ContDiff.sum (s := Finset.univ)
      (f := fun l q ↦ Geometry.Coeff.speeds j l * ppart q l)
      (fun l _ ↦ contDiff_const.mul (hp l))
  have hY (j : Fin 3) : ContDiff ℝ ω (fun q : State 6 ↦
      -((Geometry.coeff (Ypart q)).Rhat.mulVec (Geometry.Coeff.speeds.mulVec (ppart q)) j)) :=
    (ContDiff.sum (s := Finset.univ) (f := fun k q ↦
      (Geometry.coeff (Ypart q)).Rhat j k * Geometry.Coeff.speeds.mulVec (ppart q) k) (fun k _ ↦
      ((Geometry.matrix_entries_analytic j k).2.1.comp Ypart_smooth).mul (hD k))).neg
  have hQ : ContDiff ℝ ω (fun q : State 6 ↦ Geometry.phi (ppart q)) :=
    (((hp 0).mul (hp 1)).add ((contDiff_const.mul (hp 0)).mul (hp 2))).add ((hp 1).mul (hp 2))
  have hc (j : Fin 3) := ((coefficient_smooth j).comp Ypart_smooth).mul hQ
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hY 0
  · exact hY 1
  · exact hY 2
  · exact hc 0
  · exact hc 1
  · exact hc 2

end MajdaGradientBlowup.Drivers
