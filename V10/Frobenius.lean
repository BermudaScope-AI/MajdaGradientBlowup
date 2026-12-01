import V10.NonRich

/-! Pointwise bracket obstruction and the absence of local regular Riemann invariants. -/

noncomputable section
open MajdaLi MajdaLi.Geometry Set Filter
open scoped ContDiff Topology

namespace V10.Structure

def physicalRow (i : Fin 3) (u w : MajdaLi.V) := left (chartEquiv.symm u) i w

theorem physical_duality (u : MajdaLi.V) (i j : Fin 3) :
    physicalRow i u (right j u) = (1 : Geometry.Mat) i j := by
  obtain ⟨Y,rfl⟩ := chart_bijective.surjective u
  rw [right_chart]
  change left (chartEquiv.symm (chartEquiv Y)) i _ = _
  rw [Equiv.symm_apply_apply, left_right]

/-- No nonempty open set supports a regular C² invariant whose differential at each point
is a nonzero multiple of the designated left eigenform. -/
def NoLocalInvariant : Prop :=
  ∀ i : Fin 3, ∀ O : Set MajdaLi.V, IsOpen O → O.Nonempty →
    ¬ ∃ (f g : MajdaLi.V → ℝ), ContDiffOn ℝ 2 f O ∧
      ∀ u ∈ O, g u ≠ 0 ∧ ∀ w, fderiv ℝ f u w = g u * physicalRow i u w

theorem noLocalInvariant : NoLocalInvariant := by
  rintro i O hO ⟨u,hu⟩ ⟨f,g,hf,hg⟩
  obtain ⟨j,k,hij,hik,_,hb⟩ := allThreeNonInvolutive u i
  have hz (l : Fin 3) (hil : i ≠ l) :
      (fun x ↦ fderiv ℝ f x (right l x)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hO.mem_nhds hu] with x hx
    rw [(hg x hx).2, physical_duality]
    simp [hil]
  have dj := (hz j hij).fderiv_eq (𝕜 := ℝ)
  have dk := (hz k hik).fderiv_eq (𝕜 := ℝ)
  have hh := VectorField.fderiv_apply_lieBracket (n := 2)
    ((hf u hu).contDiffAt (hO.mem_nhds hu)) (by simp)
    ((rightSmooth k).differentiable (by simp) u) ((rightSmooth j).differentiable (by simp) u)
  rw [dk,dj] at hh
  simp [fderiv_const_apply] at hh
  rw [(hg u hu).2] at hh
  exact (mul_ne_zero (hg u hu).1 hb) hh

end V10.Structure
