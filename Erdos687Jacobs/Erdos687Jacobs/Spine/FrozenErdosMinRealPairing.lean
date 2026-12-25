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
    PAP687.centeredIncidenceEntry]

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

/-- Strict aggregate real-deviation bound from a strict adjoint-energy
provider, after identifying the population size with the finite type. -/
theorem frozenErdosMin_realDeviation_lt_margin_of_adjointProvider
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) (N H : ℝ)
    (hN : N = Fintype.card S)
    (hNpos : 0 < N)
    (hmargin : 0 ≤ 1 - H)
    (hEnergy : frozenErdosMinAdjointProvider
      hit density b (fun _ => (1 : ℂ)) N H) :
    |∑ p : P, frozenErdosMinRealPrimeDeviation hit density p (b p)| <
      (1 - H) * N := by
  let V : S → ℂ :=
    frozenErdosMinAdjointVector hit density b (fun _ => (1 : ℂ))
  have hCauchy :
      ‖∑ n : S, V n‖ ≤
        Real.sqrt N * Real.sqrt (frozenErdosMinAdjointEnergy V) :=
    frozenErdosMin_adjoint_sum_cauchy_of_card V N hN
  have hmul :
      Real.sqrt N * Real.sqrt (frozenErdosMinAdjointEnergy V) <
        Real.sqrt N * ((1 - H) * Real.sqrt N) :=
    mul_lt_mul_of_pos_left hEnergy (Real.sqrt_pos.2 hNpos)
  have hsquare : (Real.sqrt N) ^ 2 = N :=
    Real.sq_sqrt (le_of_lt hNpos)
  calc
    |∑ p : P, frozenErdosMinRealPrimeDeviation hit density p (b p)|
        ≤ ‖∑ n : S, V n‖ := by
          simpa [V] using
            frozenErdosMin_realDeviation_abs_le_adjoint_norm hit density b
    _ ≤ Real.sqrt N * Real.sqrt (frozenErdosMinAdjointEnergy V) :=
      hCauchy
    _ < (1 - H) * N := by
      calc
        Real.sqrt N * Real.sqrt (frozenErdosMinAdjointEnergy V)
            < Real.sqrt N * ((1 - H) * Real.sqrt N) := hmul
        _ = (1 - H) * N := by nlinarith [hsquare]

end Erdos687Jacobs.Spine
