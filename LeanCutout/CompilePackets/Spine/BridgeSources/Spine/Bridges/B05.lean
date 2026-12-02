import Spine.Bridges.Prelude
import Spine.M04.DualGP

/-! # B05 · Finite variational packet

Implementation brief: Spine/bridges/B05.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B05

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The unique coefficient solving the finite shifted Gram equation realizes the maximum.
The equation spells out the inverse action without choosing a matrix basis. -/
def conclusion {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] (i : K →ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Y) (r z : Y) : Prop :=
  let Ξ := L.comp i.toContinuousLinearMap
  let b := Ξ.adjoint r
  L (L.adjoint z) + z = r →
    (∃! cStar : K, cStar + Ξ.adjoint (Ξ cStar) = b) ∧
    (∀ cStar : K, cStar + Ξ.adjoint (Ξ cStar) = b →
      packetScore L r (i cStar) = ⟪b, cStar⟫_ℝ ∧
      ∀ c : K, packetScore L r (i c) ≤ packetScore L r (i cStar)) ∧
    (∀ c : K, packetScore L r (i c) ≤ ⟪r, L (L.adjoint z)⟫_ℝ)

/-- The score of a supplied correction already transfers to the native normal mass. -/
theorem normalMass_of_libraryScore (L : X →L[ℝ] Y) (r z : Y) (h : X) (η : ℝ)
    (hz : L (L.adjoint z) + z = r) (score : η * ‖r‖ ^ 2 ≤ packetScore L r h) :
    η * ‖r‖ ^ 2 ≤ ⟪r, L (L.adjoint z)⟫_ℝ :=
  score.trans (packetScore_le_normalMass L r z h hz)

end

end AttackOnStokes.Bridges.B05
