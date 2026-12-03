import MajdaGradientBlowup.Statement

open Set

namespace MajdaGradientBlowup

/-- Per-packet consequences needed for assembly. Here ε is chosen *after* S.
The norm, support, time window and the physical PDE refer to the same solution. -/
def SinglePackets : Prop :=
  ∀ S ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ (1/3106368 : ℝ)*(1-S)^326402 →
    ∃ (τ : ℝ) (u : Field 3), S < τ ∧ Classical univ flux (fun _ ↦ 0) (packetDatum ε) u τ ∧
      ∀ t ∈ Icc 0 S,
        ((32/(1-t)-1)/6 ≤ ‖deriv (u t) 0‖) ∧
        (∀ x, ‖u t x‖ ≤ 2 ∧ ‖deriv (u t) x‖ ≤ 768/(1-t) ∧
          (3+t < |x| → u t x = 0))

end MajdaGradientBlowup
