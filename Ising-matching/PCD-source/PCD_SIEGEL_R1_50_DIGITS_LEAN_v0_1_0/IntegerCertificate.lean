import Init

/-!
Exact integer certificate for the 50-place rounding cell of the finite R=1,
d=3, q=2 endpoint. This module needs Lean core only. All checks use `decide`,
not `native_decide`; no project axioms or admitted proofs are introduced.
The real-root interpretation is proved separately in RootCertificate.lean.
-/

namespace PCD.SiegelEndpoint.IntegerCertificate

def numerator : Nat :=
  16731682234439568039121363749116424333793795210633

def scale : Nat := 10 ^ 50
def denominator : Nat := 2 * scale
def lowerNumerator : Nat := 2 * numerator - 1
def upperNumerator : Nat := 2 * numerator + 1

theorem positive_scale : 0 < scale := by decide
theorem cell_in_unit_interval :
    0 < lowerNumerator ∧ lowerNumerator < upperNumerator ∧
    upperNumerator < denominator := by decide

/-- At the lower rounding boundary, 3*(1-p)^6 is strictly above 1. -/
theorem lower_boundary_sign :
    denominator ^ 6 < 3 * (denominator - lowerNumerator) ^ 6 := by decide

/-- At the upper rounding boundary, 3*(1-p)^6 is strictly below 1. -/
theorem upper_boundary_sign :
    3 * (denominator - upperNumerator) ^ 6 < denominator ^ 6 := by decide

theorem exact_cell_width : upperNumerator - lowerNumerator = 2 := by decide

#print axioms lower_boundary_sign
#print axioms upper_boundary_sign

end PCD.SiegelEndpoint.IntegerCertificate
