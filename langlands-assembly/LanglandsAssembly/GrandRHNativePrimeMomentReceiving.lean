import LanglandsAssembly.GrandRHHVRTransferCollapse
import LanglandsAssembly.GrandRHPrimeTail
import LanglandsAssembly.GrandRHNativeAAUR

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHNativePrimeMomentReceiving

open GrandRHArithmeticSkeleton
open GrandRHPrimeTail
open GrandRHNativeCircle
open GrandRHNativeAAUR
open GrandRHAxiomTransport

/-!
# Native prime-moment receiving theorems

The HVR-transfer collapse shows that the registered Bernstein-growth HVR
endpoint contributes no extra mathematical content beyond ordinary Toeplitz /
weighted-L2 positivity.  These receiving theorems therefore remove the HVR
endpoint from the capstone entirely.

All remaining hypotheses are explicit arithmetic, analytic, or representation
conditions.
-/

/-- Weighted-L2 plus the explicit prime-moment tail package closes completed
Grand RH on the covered automorphic universe, with no historical HVR endpoint. -/
theorem GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (h : AutomorphicWeightedL2 A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2
    A C U coverage
    (exponentialTail_of_primeMoment A I P E)
    obs h

/-- The concrete arithmetic unitary-orbit representation is an equivalent
native receiving condition. -/
theorem GRAND_RH_COMPLETED_FROM_AAUR_AND_PRIME_MOMENT
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (h : AutomorphicAAUR A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_AAUR
    A C U coverage
    (exponentialTail_of_primeMoment A I P E)
    obs h

end GrandRHNativePrimeMomentReceiving
end LanglandsAssembly
