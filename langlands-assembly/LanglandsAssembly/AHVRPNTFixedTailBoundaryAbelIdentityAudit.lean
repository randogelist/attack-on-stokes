import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryAbelIdentityAudit

open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryAbelIdentity

/-!
# Boundary L1 Abel identity audit

The actual compact-height boundary L1 sequence is now wired to the scalar
fixedTailStep kernel by an exact Banach-valued summation-by-parts identity.
No tail inequality or RH-level proposition is asserted here.
-/

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (f : ℕ → ℝ) (m N : ℕ) :
    weightedIncrementBlock A f m N =
      f (m + (N - 1)) • (A (m + N) - A m) -
        ∑ i ∈ Finset.range (N - 1),
          (f (m + i + 1) - f (m + i)) •
            (A (m + i + 1) - A m) :=
  weightedIncrementBlock_by_parts A f m N

example (b : ℝ) (n : ℕ) :
    boundaryWeight b n - boundaryWeight b (n + 1) =
      fixedTailStep b ((n + 2 : ℕ) : ℝ) :=
  boundaryWeight_sub_succ b n

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (m N : ℕ) :
    boundaryAbelBlock χ T b m N =
      boundaryWeight b (m + (N - 1)) •
        (boundaryL1 χ T (m + N) - boundaryL1 χ T m) +
      ∑ i ∈ Finset.range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
          (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m) :=
  boundaryAbelBlock_by_parts χ T b m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity.sum_shifted_increment
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity.weightedIncrementBlock_by_parts
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity.boundaryWeight_sub_succ
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity.boundaryAbelBlock_by_parts

end AHVRPNTFixedTailBoundaryAbelIdentityAudit
end LanglandsAssembly
