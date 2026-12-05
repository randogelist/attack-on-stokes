import LanglandsAssembly.GrandRHPrimeTail
import LanglandsAssembly.GrandRHNativeCircle

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHWeightedL2PrimeMomentReceiving

open GrandRHArithmeticSkeleton
open GrandRHPrimeTail
open GrandRHNativeCircle
open GrandRHAxiomTransport

/-!
# Minimal weighted-L2 prime-moment receiver

This module deliberately avoids GrandRHNativeDensity and GrandRHNativeAAUR.
The completed-RH receiver needs only the already-native weighted-L2 criterion
together with the explicit prime-moment tail package.
-/

/-- Weighted-L2 plus the explicit prime-moment tail package closes completed
Grand RH on the covered automorphic universe, with no HVR or circle-density
dependency. -/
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

end GrandRHWeightedL2PrimeMomentReceiving
end LanglandsAssembly
