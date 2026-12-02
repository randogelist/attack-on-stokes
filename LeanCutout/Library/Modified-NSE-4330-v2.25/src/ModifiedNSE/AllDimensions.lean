import ModifiedNSE.Periodic
import ModifiedNSE.Euclidean
import ModifiedNSE.DimensionOne
import ModifiedNSE.ShearGeneral

/-! Whole-space and periodic regularity in ordinary Fourier coordinates in
each dimension. Existence and estimates are data used by these results. -/

set_option autoImplicit false

namespace ModifiedNSE.AllDimensions
noncomputable section
open scoped ENNReal

abbrev PeriodicDatum (d : ℕ) := {a : Physical.Field d // Periodic.Admissible a}

structure PeriodicInputs {d : ℕ} (ν : ℝ) (a : PeriodicDatum d) where
  velocity : Physical.Velocity d
  pressure : Periodic.Pressure d
  lifetime : ℝ≥0∞
  front : Periodic.MaximalFront ν a.val velocity pressure lifetime
  tower : PeriodicGalerkinTower ν (Physical.coeff a.val)
  estimates : Periodic.Estimates velocity lifetime
  approximation : Periodic.Approximation tower velocity lifetime

structure WholeSpaceInputs {d : ℕ} (ν : ℝ) (a : Euclidean.Datum d) where
  velocity : Euclidean.Velocity d
  pressure : Euclidean.Pressure d
  lifetime : ℝ≥0∞
  front : Euclidean.MaximalFront ν a velocity pressure lifetime
  family : Euclidean.FriedrichsFamily ν a
  estimates : Euclidean.Estimates family velocity lifetime

def NSE_A (d : ℕ) (ν : ℝ) : Prop := ∀ a : Euclidean.Datum d, Euclidean.Regular ν a

def NSE_B (d : ℕ) (ν : ℝ) : Prop := ∀ a : PeriodicDatum d, Periodic.Regular ν a.val

variable {d : ℕ} {ν : ℝ}

theorem periodic_datum (hν : 0 < ν) {a : PeriodicDatum d} (p : PeriodicInputs ν a) :
    Periodic.Regular ν a.val ↔ Periodic.FourierFinite p.tower :=
  Periodic.regular_iff_fourierFinite hν p.front p.tower p.estimates p.approximation

theorem wholeSpace_datum (hν : 0 < ν) {a : Euclidean.Datum d} (w : WholeSpaceInputs ν a) :
    Euclidean.Regular ν a ↔ Euclidean.FourierFinite w.family :=
  Euclidean.regular_iff_fourierFinite_of_estimates hν w.front w.family w.estimates

/-- Both universal regularity statements have their own Fourier test. -/
theorem modified_nse_dimension (hν : 0 < ν)
    (wp : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    (NSE_A d ν ↔ ∀ a : Euclidean.Datum d, Euclidean.FourierFinite (wp a).family) ∧
    (NSE_B d ν ↔ ∀ a : PeriodicDatum d, Periodic.FourierFinite (pp a).tower) := by
  exact ⟨⟨fun h a => (wholeSpace_datum hν (wp a)).mp (h a),
            fun h a => (wholeSpace_datum hν (wp a)).mpr (h a)⟩,
         ⟨fun h a => (periodic_datum hν (pp a)).mp (h a),
            fun h a => (periodic_datum hν (pp a)).mpr (h a)⟩⟩

/-- The two universal Fourier tests transfer exactly when the physical
regularity assertions transfer in this same dimension. -/
theorem fourier_transfer_iff (hν : 0 < ν)
    (wp : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    ((∀ a : Euclidean.Datum d, Euclidean.FourierFinite (wp a).family) ↔
      ∀ a : PeriodicDatum d, Periodic.FourierFinite (pp a).tower) ↔
    (NSE_A d ν ↔ NSE_B d ν) := by
  obtain ⟨hA, hB⟩ := modified_nse_dimension hν wp pp
  exact ⟨fun h => hA.trans (h.trans hB.symm), fun h => hA.symm.trans (h.trans hB)⟩

/-- With an A/B transfer and a certified regular class for this dimension,
only its complement has to satisfy the periodic Fourier test. -/
theorem nseA_iff_remaining_torus_test (hν : 0 < ν)
    (transfer : NSE_A d ν ↔ NSE_B d ν)
    (K : Set (PeriodicDatum d))
    (regularOnK : ∀ a ∈ K, Periodic.Regular ν a.val)
    (pp : ∀ a : PeriodicDatum d, PeriodicInputs ν a) :
    NSE_A d ν ↔ ∀ a : PeriodicDatum d, a ∉ K → Periodic.FourierFinite (pp a).tower := by
  apply transfer.trans
  constructor
  · intro h a _
    exact (periodic_datum hν (pp a)).mp (h a)
  · intro h a
    by_cases ha : a ∈ K
    · exact regularOnK a ha
    · exact (periodic_datum hν (pp a)).mpr (h a ha)

end
end ModifiedNSE.AllDimensions
