import RHRed.GIGAGP.M149Proof.Scan

/-!
Optional compiler-backed evaluation of the finite range. No theorem about
the physical machine or the implication from nonhalting to Dirichlet GRH
imports this file. The general soundness theorem is checked independently
in Scan.lean. This additional check trusts Lean's native evaluator.
-/

set_option autoImplicit false
namespace GPArithmetic.M149.Check

theorem computed : allRows = true := by native_decide

theorem computed_comparisons : FiniteComparisons := finiteComparisons computed

#print axioms finiteComparisons
#print axioms computed
#print axioms computed_comparisons
end GPArithmetic.M149.Check
