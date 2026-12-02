import AHVRPrimePrincipalBoundary
import AHVRPrimeGermData
import AHVRCharacterZeroFree

namespace AHVR
open PrimeReconstruction

/-- Continuation at conductor one, with the boundary integral identified by the local principal parts of xi. -/
theorem principal_zeroCountingMeasure_from_continuedPrimePowers :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) :=
  continuedPrimeReconstruction_of_nonvanishing_and_limit 1 DirichletCharacter.isPrimitive_one_level_one
    (Character.completion_ne_zero_right 1) principal_zeroStatistic_from_logDerivative

end AHVR
