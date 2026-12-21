import FRONTIER_PRIME.Euler.PointUnits
import FRONTIER_PRIME.Euler.PointTrace

/-! The length formula alone gives unit periodicity. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def frameLengths (δ : ℝ) (A : ClassGroup (𝓞 K) → logSpace K → LatticeFrame (Coord K)) : Prop :=
  ∀ t y C n, minkowskiSquare (archChart K (t,y) + latticeLog K C δ n) =
    ‖scaleFrame (A C y) t (fun i => (n.val i : ℝ))‖^2

theorem lengths_periodic (δ : ℝ) (A : ClassGroup (𝓞 K) → logSpace K → LatticeFrame (Coord K))
    (hv : frameLengths K δ A) (t : ℝ) (C : ClassGroup (𝓞 K)) (g : unitLattice K) (y : logSpace K) :
    latticeTheta (scaleFrame (A C (g +ᵥ y)) t) = latticeTheta (scaleFrame (A C y) t) := by
  letI : Nonempty (Coord K) := Fintype.card_pos_iff.mp
    ((card_coord K).symm ▸ (Module.finrank_pos : 0 < Module.finrank ℚ K))
  obtain ⟨e,he⟩ := translate_unit K g
  have hc : Function.Injective (fun r : ℝ => r - 1) := by
    intro a b h
    change a - 1 = b - 1 at h
    linarith
  apply hc
  change latticeTheta (scaleFrame (A C (g +ᵥ y)) t) - 1 =
    latticeTheta (scaleFrame (A C y) t) - 1
  rw [← (frameTerm_spec _ _).2, ← (frameTerm_spec _ _).2]
  refine Eq.trans ?_ ((unitPermutation K C e).tsum_eq (frameTerm (A C y) t))
  refine tsum_congr fun n => ?_
  unfold frameTerm
  rw [← hv, ← hv, he, latticeLog_unit, add_assoc, add_left_comm (unitPlaceVector e)]

end
end FrontierPrime.Expanded.IdealOrbit
