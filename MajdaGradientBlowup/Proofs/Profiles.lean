import MajdaGradientBlowup.EnvelopeData
import MajdaGradientBlowup.SupProfiles

/-! The trigonometric approximate profile as a bounded continuous spatial function.
These elementary definitions and lemmas are copied from MajdaGradientBlowup/FinalConstruction.lean,
ending before any construction of a physical solution. -/
noncomputable section
open MajdaGradientBlowup Set Filter Metric
open scoped Topology BoundedContinuousFunction BigOperators ContDiff
open MajdaGradientBlowup.Transport MajdaGradientBlowup.CharacteristicEstimates

namespace MajdaGradientBlowup.Proofs.Profiles

private def cx (k : ℝ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x ↦ Real.cos (k*x)) (by fun_prop) 1 (fun x ↦ Real.abs_cos_le_one _)
private def sx (k : ℝ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x ↦ Real.sin (k*x)) (by fun_prop) 1 (fun x ↦ Real.abs_sin_le_one _)

private def cosMode (j : Fin 6) (ε t : ℝ) : ℝ →ᵇ ℝ :=
  Real.cos (Resonance.frequency j*(t/ε)) • cx (Resonance.wave j/ε) -
    Real.sin (Resonance.frequency j*(t/ε)) • sx (Resonance.wave j/ε)

private def sinMode (j : Fin 6) (ε t : ℝ) : ℝ →ᵇ ℝ :=
  Real.cos (Resonance.frequency j*(t/ε)) • sx (Resonance.wave j/ε) +
    Real.sin (Resonance.frequency j*(t/ε)) • cx (Resonance.wave j/ε)

private theorem cosMode_eval (j : Fin 6) (ε t x : ℝ) :
    cosMode j ε t x = Real.cos (Resonance.mode j (x/ε) (t/ε)) := by
  change Real.cos _ * Real.cos _ - Real.sin _ * Real.sin _ = _
  rw [Resonance.mode, Real.cos_add, show Resonance.wave j / ε * x = Resonance.wave j * (x/ε) by ring]
  ring

private theorem sinMode_eval (j : Fin 6) (ε t x : ℝ) :
    sinMode j ε t x = Real.sin (Resonance.mode j (x/ε) (t/ε)) := by
  change Real.cos _ * Real.sin _ + Real.sin _ * Real.cos _ = _
  rw [Resonance.mode, Real.sin_add, show Resonance.wave j / ε * x = Resonance.wave j * (x/ε) by ring]
  ring

private theorem cosMode_cont (j : Fin 6) (ε : ℝ) : Continuous (cosMode j ε) := by
  unfold cosMode
  fun_prop

private theorem sinMode_cont (j : Fin 6) (ε : ℝ) : Continuous (sinMode j ε) := by
  unfold sinMode
  fun_prop

private def coeffBCF (b : ℝ →ᵇ V) (j : Fin 6) : ℝ →ᵇ ℝ :=
  let u := coordBCF b
  ![(1/32 : ℝ) • (u 1*u 2), (1/8 : ℝ) • (u 0*u 2), (1/32 : ℝ) • (u 0*u 1),
    (1/32 : ℝ) • (u 0*u 1), (1/8 : ℝ) • (u 0*u 2), (1/32 : ℝ) • (u 1*u 2)] j

private theorem coeffBCF_eval (b : ℝ →ᵇ V) (j : Fin 6) (x : ℝ) :
    coeffBCF b j x = Resonance.coeff (b x) j := by
  fin_cases j <;> simp [coeffBCF, Resonance.coeff, coordBCF, smul_eq_mul] <;> ring

private theorem coeffBCF_cont (j : Fin 6) : Continuous (fun b : ℝ →ᵇ V ↦ coeffBCF b j) := by
  have h (i k : Fin 3) (c : ℝ) : Continuous (fun b : ℝ →ᵇ V ↦ c • (coordBCF b i * coordBCF b k)) :=
    ((coordBCF_continuous i).mul (coordBCF_continuous k)).const_smul c
  fin_cases j <;> exact h _ _ _

/-- The leading profile in the spatial supremum norm used at the endpoint. -/
def leadingSup (b : Profiles) (ε t : ℝ) : ℝ →ᵇ V :=
  packBCF fun i ↦ coordBCF (b t) i * cosMode (Resonance.carrier i) ε t

theorem leadingSup_eval (b : Profiles) (ε t x : ℝ) :
    leadingSup b ε t x = Resonance.profile (b t x) (x/ε) (t/ε) := by
  ext i
  change (coordBCF (b t) i * cosMode (Resonance.carrier i) ε t) x = _
  simp [Resonance.profile, cosMode_eval, coordBCF]

theorem leadingSup_cont {b : Profiles} {I : Set ℝ} (hb : ContinuousOn b I) (ε : ℝ) :
    ContinuousOn (leadingSup b ε) I := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact ((coordBCF_continuous i).comp_continuousOn hb).mul
    (cosMode_cont (Resonance.carrier i) ε).continuousOn

def approxSup (b : Profiles) (ε t : ℝ) : ℝ →ᵇ V :=
  packBCF fun i ↦ coordBCF (b t) i * cosMode (Resonance.carrier i) ε t + ε •
    ∑ j : Fin 6, (Resonance.rate i j)⁻¹ • (coeffBCF (b t) j * sinMode j ε t)

theorem approxSup_eval (b : Profiles) (ε t x : ℝ) :
    approxSup b ε t x = approxField ε (fun t ↦ b t) t x := by
  ext i
  change (coordBCF (b t) i * cosMode (Resonance.carrier i) ε t +
    ε • ∑ j : Fin 6, (Resonance.rate i j)⁻¹ • (coeffBCF (b t) j * sinMode j ε t)) x = _
  simp [approxField, Resonance.approximate, Resonance.profile, Resonance.corrector, cosMode_eval,
    sinMode_eval, coeffBCF_eval, coordBCF, div_eq_inv_mul, smul_eq_mul, mul_assoc]

theorem approxSup_cont {b : Profiles} {I : Set ℝ} (hb : ContinuousOn b I) (ε : ℝ) :
    ContinuousOn (approxSup b ε) I := by
  apply packBCF_lip.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (((coordBCF_continuous i).comp_continuousOn hb).mul (cosMode_cont _ ε).continuousOn).add
    ((continuousOn_finsetSum Finset.univ fun j _ ↦
      (((coeffBCF_cont j).comp_continuousOn hb).mul
        (sinMode_cont j ε).continuousOn).const_smul (Resonance.rate i j)⁻¹).const_smul ε)

end MajdaGradientBlowup.Proofs.Profiles
