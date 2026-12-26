import MasterPackage.HardyLittlewood.Spine.Count
import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.HardyLittlewood

open ChallengerDefinitions ArithmeticSpecialisations AffineSingularSeriesPositivityV33

/-- The first Hardy–Littlewood conjecture in ordinary prime counts,
with a convergent, strictly positive Euler product for each admissible H. -/
def PrimeTupleAsymptotic : Prop :=
  ∀ H : ShiftPattern, H.Nonempty → H.Admissible →
    H.SingularSeriesConverges ∧ 0 < H.singularSeries ∧
      Tendsto (fun X : ℕ =>
        (primeTupleCount H X : ℝ) * (Real.log (X : ℝ)) ^ H.shifts.card / (X : ℝ))
        atTop (𝓝 H.singularSeries)

/-- Conditional transfer from the project's weighted fixed-shift statement.
No estimate uniform in H and no general affine correlation law is required. -/
theorem HARDY_LITTLEWOOD_FIXED_SHIFT_TO_PRIME_TUPLE_COUNT
    (h : ShiftPattern.HardyLittlewoodFixedShiftConjecture) :
    PrimeTupleAsymptotic := by
  intro H hne hadm
  obtain ⟨hconv, hcorr⟩ := h H hne hadm
  have he := shiftPattern_eligible H hne hadm
  exact ⟨hconv,
    ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE H.toAffineSystem he.2.2 hconv,
    count_limit_of_weighted H he.2.1 hcorr⟩

#print axioms HARDY_LITTLEWOOD_FIXED_SHIFT_TO_PRIME_TUPLE_COUNT

end MasterPackage.HardyLittlewood
