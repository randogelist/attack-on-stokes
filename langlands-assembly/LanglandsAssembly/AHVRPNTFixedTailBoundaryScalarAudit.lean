import LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryScalarAudit

open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryAbelBound
open AHVRPNTFixedTailBoundaryScalar

/-!
# Boundary Abel scalar reduction audit

All scalar pieces of the compact-height boundary Abel estimate are now reduced
to the start power (m+2)^(a-b). No arithmetic or RH-level input occurs here.
-/

example (a b : ℝ) (n : ℕ) :
    boundaryWeight b n * boundaryGrowth a n =
      Real.rpow ((n + 2 : ℕ) : ℝ) (a - b) :=
  boundaryWeight_mul_growth a b n

example
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (m N : ℕ) :
    (∑ i ∈ Finset.range N,
      fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
        boundaryGrowth a (m + i + 1)) ≤
      fixedTailCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) :=
  BOUNDARY_KERNEL_SUM_LE_START a b ha hb hab m N

example
    (b : ℝ) (hb : 0 ≤ b)
    (m N : ℕ) :
    (∑ i ∈ Finset.range N,
      fixedTailStep b ((m + i + 2 : ℕ) : ℝ)) ≤
      boundaryWeight b m :=
  BOUNDARY_STEP_SUM_LE_START b hb m N

example
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (m N : ℕ) (hN : 0 < N) :
    boundaryWeight b (m + (N - 1)) *
        boundaryGrowth a (m + N) ≤
      Real.rpow 2 a *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) :=
  TERMINAL_WEIGHT_GROWTH_LE_START a b ha hab m N hN

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.boundaryWeight_mul_growth
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.fixedTailStep_mul_growth
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.BOUNDARY_KERNEL_SUM_LE_START
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.BOUNDARY_STEP_SUM_LE_START
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.boundaryWeight_antitone
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryScalar.TERMINAL_WEIGHT_GROWTH_LE_START

end AHVRPNTFixedTailBoundaryScalarAudit
end LanglandsAssembly
