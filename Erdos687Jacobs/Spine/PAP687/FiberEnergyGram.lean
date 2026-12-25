import Spine.PAP687.ResidueFiberEnergy

/-!
PAP-687 prelean: fiber-aggregated collision Gram as an exact
quadratic form. The finite fiber partition is supplied by the
certificate from D256.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {I : Type*} (q : ℕ)
variable (S : Finset I) (e : I → ZMod q) (u : I → ℂ)

/-- Squared L2 energy of the residue-fiber coefficient vector. -/
def residueFiberL2Energy : ℝ :=
  ∑ r ∈ S.image e, ‖residueFiberCoefficient q S e u r‖ ^ 2

/-- The collision Gram equals the fiber L2 energy. -/
theorem collisionEnergy_eq_fiberL2
    (C : ResidueFiberEnergyCertificate q S e u) :
    collisionFiberEnergy q S e u =
      residueFiberL2Energy q S e u := by
  exact C.identity

/-- The collision energy is bounded by an explicit fiber-energy
budget once a bound on the aggregated coefficients is supplied. -/
theorem collisionEnergy_le_fiberBudget
    (C : ResidueFiberEnergyCertificate q S e u)
    (B : ℝ)
    (hB : residueFiberL2Energy q S e u ≤ B) :
    collisionFiberEnergy q S e u ≤ B := by
  rw [collisionEnergy_eq_fiberL2 C]
  exact hB

end Erdos687Jacobs.Spine.PAP687
