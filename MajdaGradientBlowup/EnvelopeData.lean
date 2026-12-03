import MajdaGradientBlowup.PacketInitial

noncomputable section

open Set

namespace MajdaGradientBlowup.FinalConstruction

/-- The envelope information consumed by the single-packet comparison. Its values are
bounded continuous functions of the entire spatial line and are continuous in that norm. -/
structure EnvelopeData (S : ℝ) where
  profile : CharacteristicEstimates.Profiles
  continuous : ContinuousOn profile (Icc 0 S)
  initial : ∀ x, profile 0 x = PacketInitial.b₀ x
  bound : ∀ t ∈ Icc 0 S, ∀ x i, |profile t x i| ≤ Resonance.mass i * Tracking.F t
  center : ∀ t ∈ Icc 0 S, profile t 0 1 = 32 * Tracking.F t
  along : ∀ i x₀ s, s ∈ Ioo 0 S →
    CharacteristicEstimates.EnvelopeAt (fun t ↦ profile t) i s x₀

end MajdaGradientBlowup.FinalConstruction
