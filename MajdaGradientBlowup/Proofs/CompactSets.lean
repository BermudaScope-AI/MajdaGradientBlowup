import MajdaGradientBlowup.PaperStatement

/-! Definition 6.12 and the strict-interior margin used before continuation. -/
noncomputable section
open MajdaGradientBlowup Set Filter
open scoped Topology ContDiff
namespace MajdaGradientBlowup.Proofs.StateSets

def normalized (U : V) := Bounds.baseInv.mulVec (Geometry.chartEquiv.symm U)

private theorem base_right (Y : V) : Bounds.base.mulVec (Bounds.baseInv.mulVec Y) = Y := by
  have hl := Geometry.Coeff.left_right (Geometry.coeff 0)
    ((zero_lt_one.trans (Geometry.chart_r_bounds 0).1).ne')
  change (Geometry.coeff 0).Rhat.mulVec ((Geometry.coeff 0).Lhat.mulVec Y) = Y
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hl,Matrix.one_mulVec]

theorem compact_iff {U : V} {r : ℝ} :
    U ∈ FinalConstruction.paperCompact r ↔ ‖normalized U‖ ≤ r := by
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    change ‖Bounds.baseInv.mulVec (Geometry.chartEquiv.symm (Geometry.chartEquiv (Bounds.base.mulVec v)))‖ ≤ r
    rw [Equiv.symm_apply_apply,Bounds.base_cancel]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  · intro hv
    refine ⟨Geometry.chartEquiv.symm U,⟨normalized U,?_,base_right _⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    · exact Geometry.chartEquiv.apply_symm_apply U

theorem continuous_normalized : Continuous normalized := by
  have h : Continuous (fun v : V ↦ Bounds.baseInv.mulVec v) := by
    apply continuous_pi
    intro i
    change Continuous (fun v : V ↦ ∑ j, Bounds.baseInv i j * v j)
    fun_prop
  exact h.comp Geometry.inverse_analytic.continuous

theorem half_subset_interior : PaperFrozen.Khalf ⊆ interior PaperFrozen.K := by
  intro U hU
  have hsmall := compact_iff.mp (show U ∈ FinalConstruction.paperCompact (3/40) from hU)
  have hlt : ‖normalized U‖ < 3/20 := lt_of_le_of_lt hsmall (by norm_num)
  have hopen : IsOpen {v : V | ‖normalized v‖ < 3/20} := isOpen_lt continuous_normalized.norm continuous_const
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hopen.mem_nhds hlt)
    (fun v (hv : ‖normalized v‖ < 3/20) ↦ compact_iff.mpr hv.le)

end MajdaGradientBlowup.Proofs.StateSets
