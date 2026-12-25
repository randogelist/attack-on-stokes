import Erdos687Jacobs.Spine.FrozenErdosMinCauchy

/-!
# FROZEN_ERDOS_MIN — real-part identification of the selected pairing

For unit selector coefficients, the real part of the sparse-adjoint
pairing is exactly the sum of the real selected occupancy deviations.
This is finite algebra, independent of any analytic estimate.
-/ 

namespace Erdos687Jacobs.Spine

open PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S] [DecidableEq B]

/-- Real selected-residue deviation written as a finite indicator sum. -/
def frozenErdosMinRealPrimeDeviation
    (hit : P → B → S → Prop) (density : P → ℝ)
    (p : P) (b : B) : ℝ :=
  ∑ n : S, (if hit p b n then (1 : ℝ) else 0) - density p

/-- The real part of one complex centered incidence column is the
corresponding real indicator deviation. -/
theorem frozenErdosMin_real_selectedDiscrepancy
    (hit : P → B → S → Prop) (density : P → ℝ)
    (p : P) (b : B) :
    Complex.re (PAP687.selectedDiscrepancy hit density p b) =
      frozenErdosMinRealPrimeDeviation hit density p b := by
  classical
  simp [PAP687.selectedDiscrepancy,
    frozenErdosMinRealPrimeDeviation,
    PAP687.centeredIncidenceEntry]

/-- With all selector coefficients equal to one, the real part of
the total selected discrepancy is the sum of real prime deviations. -/
theorem frozenErdosMin_real_totalSelectedDiscrepancy
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) :
    Complex.re
      (PAP687.totalSelectedDiscrepancy hit density b (fun _ => (1 : ℂ))) =
      ∑ p : P, frozenErdosMinRealPrimeDeviation hit density p (b p) := by
  classical
  simp [PAP687.totalSelectedDiscrepancy,
    frozenErdosMinRealPrimeDeviation,
    PAP687.selectedDiscrepancy,
    PAP687.centeredIncidenceEntry,
    Complex.re_sum]

/-- The real selected-deviation sum is the real part of the
constant-selector sparse-adjoint sum. -/
theorem frozenErdosMin_realDeviation_eq_adjoint_realPart
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) :
    (∑ p : P, frozenErdosMinRealPrimeDeviation hit density p (b p)) =
      Complex.re
        (∑ n : S,
          frozenErdosMinAdjointVector hit density b (fun _ => (1 : ℂ)) n) := by
  rw [← frozenErdosMin_real_totalSelectedDiscrepancy]
  rw [frozenErdosMin_pairing_eq_adjoint_sum]

/-- The real selected-deviation sum is bounded by the norm of the
constant-selector adjoint vector's constant pairing. -/
theorem frozenErdosMin_realDeviation_abs_le_adjoint_norm
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) :
    |∑ p : P, frozenErdosMinRealPrimeDeviation hit density p (b p)| ≤
      ‖∑ n : S,
        frozenErdosMinAdjointVector hit density b (fun _ => (1 : ℂ)) n‖ := by
  rw [frozenErdosMin_realDeviation_eq_adjoint_realPart]
  exact Complex.abs_re_le_norm _

end Erdos687Jacobs.Spine
