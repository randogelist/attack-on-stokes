import ModifiedNSE.AllDimensions
import ModifiedNSE.PeriodicBudget
import ModifiedNSE.EuclideanBudget
import ModifiedNSE.InitialEnergy
import ModifiedNSE.TwoDimensionalBudget
import ModifiedNSE.ShellObstruction

/-! The all-dimensional integrated Fourier criterion and a datum-only estimate
for the two-dimensional periodic evolution. -/

set_option autoImplicit false
namespace ModifiedNSE.AllDimensions
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ν : ℝ}

theorem periodic_datum_iff_finiteAction {a : PeriodicDatum d} (p : PeriodicInputs ν a) :
    Periodic.Regular ν a.val ↔ Periodic.FiniteAction p.tower :=
  Periodic.regular_iff_finiteAction p.front p.tower p.estimates p.approximation

theorem wholeSpace_datum_iff_finiteAction {a : Euclidean.Datum d} (w : WholeSpaceInputs ν a) :
    Euclidean.Regular ν a ↔ Euclidean.FiniteAction w.family :=
  Euclidean.regular_iff_finiteAction w.front w.family w.estimates

theorem modified_nse_dimension_action
    (wp : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    (NSE_A d ν ↔ ∀ a : Euclidean.Datum d, Euclidean.FiniteAction (wp a).family) ∧
    (NSE_B d ν ↔ ∀ a : PeriodicDatum d, Periodic.FiniteAction (pp a).tower) := by
  exact ⟨⟨fun h a => (wholeSpace_datum_iff_finiteAction (wp a)).mp (h a),
            fun h a => (wholeSpace_datum_iff_finiteAction (wp a)).mpr (h a)⟩,
         ⟨fun h a => (periodic_datum_iff_finiteAction (pp a)).mp (h a),
            fun h a => (periodic_datum_iff_finiteAction (pp a)).mpr (h a)⟩⟩

/-- Given same-dimension transfer and a regular periodic class, its complement
needs only the integrated cutoff test. -/
theorem nseA_iff_remaining_torus_action (transfer : NSE_A d ν ↔ NSE_B d ν)
    (K : Set (PeriodicDatum d)) (regularOnK : ∀ a ∈ K, Periodic.Regular ν a.val)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    NSE_A d ν ↔ ∀ a : PeriodicDatum d, a ∉ K → Periodic.FiniteAction (pp a).tower := by
  apply transfer.trans
  constructor
  · intro h a _
    exact (periodic_datum_iff_finiteAction (pp a)).mp (h a)
  · intro h a
    by_cases ha : a ∈ K
    · exact regularOnK a ha
    · exact (periodic_datum_iff_finiteAction (pp a)).mpr (h a ha)

/-- The right side depends only on viscosity and the physical datum.
The cutoff estimate uses the Galerkin equations and Bessel's inequality. -/
theorem torus_two_action_bound (hν : 0 < ν) (a : PeriodicDatum 2)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) (H : ℝ) (hH : 0 ≤ H) :
    Integrated.budgetLimit (Periodic.cutoffCharge g) H ≤
      ENNReal.ofReal ((∫ x, ‖a.val x‖ ^ 2) ^ 2 / (4 * ν)) :=
  TwoDimensional.budgetLimit_le_of_initial_energy g hν
    (InitialEnergy.kineticEnergy_coeff_le a.property) H hH

theorem torus_two_finiteAction (hν : 0 < ν) (a : PeriodicDatum 2)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) : Periodic.FiniteAction g :=
  fun n => (torus_two_action_bound hν a g ((n : ℝ) + 1) (by positivity)).trans_lt
    ENNReal.ofReal_lt_top

theorem nseB_two_of_inputs (hν : 0 < ν) (pp : ∀ a : PeriodicDatum 2, PeriodicInputs ν a) :
    NSE_B 2 ν :=
  fun a => (periodic_datum_iff_finiteAction (pp a)).mpr (torus_two_finiteAction hν a (pp a).tower)

end
end ModifiedNSE.AllDimensions
