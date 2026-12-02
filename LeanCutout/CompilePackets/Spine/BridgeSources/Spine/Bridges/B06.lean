import Spine.Bridges.Prelude
import Spine.M03.FinitePacket
import Spine.M05.SpectralProvider

/-! # B06 · HVR/QQRH spectral mass bound

Implementation brief: Spine/bridges/B06.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B06

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- Transfer a normalized scalar spectral bound at a nonzero residual to every
finite correction meeting the specified approximation budget. -/
def conclusion (L : X →L[ℝ] Y) (r z : Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (library : Set X) (ε θ η₀ : ℝ) : Prop :=
  let mass := fun t : ℝ => (μ (Set.Icc t 1)).toReal
  let moment := ∫ q : ℝ, q ∂μ
  (∀ᵐ q ∂μ, q ∈ Set.Icc (0 : ℝ) 1) →
    (r ≠ 0 → L (L.adjoint z) + z = r →
      moment = ⟪r, L (L.adjoint z)⟫_ℝ / ‖r‖ ^ 2 →
      (0 < ε → ε ≤ 1 → 0 ≤ θ → θ ≤ mass ε →
        ε * θ ≤ moment ∧ ∀ h ∈ library,
          ‖h - L.adjoint z‖ ^ 2 + ‖L (h - L.adjoint z)‖ ^ 2 ≤ ε * θ / 2 * ‖r‖ ^ 2 →
          ε * θ / 2 * ‖r‖ ^ 2 ≤ packetScore L r h) ∧
      (0 < ε → ε ≤ 1 → 0 < θ → θ ≤ mass ε →
        (∀ δ : ℝ, 0 < δ → ∃ h ∈ library,
          ‖h - L.adjoint z‖ ^ 2 + ‖L (h - L.adjoint z)‖ ^ 2 ≤ δ) →
        ∃ h ∈ library, ε * θ / 2 * ‖r‖ ^ 2 ≤ packetScore L r h) ∧
      (0 < η₀ → η₀ ≤ 1 → η₀ ≤ moment → η₀ / (2 - η₀) ≤ mass (η₀ / 2))) ∧
    (r = 0 → packetScore L r 0 = 0)

/-- With the normalization and tail loss supplied, the score estimate is pure resolvent algebra. -/
theorem score_of_mass_and_tail (L : X →L[ℝ] Y) (r z : Y) (correction : X)
    (η : ℝ) (hz : L (L.adjoint z) + z = r)
    (hmass : 2 * η * ‖r‖ ^ 2 ≤ ⟪r, L (L.adjoint z)⟫_ℝ)
    (htail : ‖correction - L.adjoint z‖ ^ 2 + ‖L (correction - L.adjoint z)‖ ^ 2
      ≤ η * ‖r‖ ^ 2) : η * ‖r‖ ^ 2 ≤ packetScore L r correction := by
  have hscore := packetScore_completion L r z correction hz
  linarith only [hmass, htail, hscore]

end

end AttackOnStokes.Bridges.B06
