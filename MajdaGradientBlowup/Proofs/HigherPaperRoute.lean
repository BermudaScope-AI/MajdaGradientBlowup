import MajdaGradientBlowup.Proofs.HigherSelected
import MajdaGradientBlowup.Proofs.PaperSP

noncomputable section
open Set Filter MajdaGradientBlowup
open scoped ContDiff Topology

namespace MajdaGradientBlowup.Proofs.PaperRoute

/-- The local data input of the Sobolev branch selects the paper's packets at S=sₙ. -/
def selectedFromLocal (h : LocalInput) : SelectedLocalPackets := chosenLocalPacket h

theorem selected_eq_packed (h : LocalInput) :
    Higher.packedTime (selectedField (selectedFromLocal h)) = packedFromLocal h :=
  rfl

theorem second_and_PDE_from_local (h : LocalInput) :
    let u := Higher.packedTime (selectedField (selectedFromLocal h))
    MajdaGradientBlowup.Proofs.C1SolutionOn univ flux datum u (Ico 0 1) ∧ ∀ t ∈ Ico 0 (1:ℝ),
      ¬BddAbove (range fun x : ℝ ↦ ‖deriv (deriv (u t)) x‖) :=
  ⟨selected_sum_solves _,fun _ ht ↦ second_of_selected_local_packets _ ht⟩

end MajdaGradientBlowup.Proofs.PaperRoute
