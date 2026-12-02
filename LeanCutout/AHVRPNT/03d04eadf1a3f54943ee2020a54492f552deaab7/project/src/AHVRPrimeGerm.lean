import AHVRPrimeGermWitness
import AHVRWitness
import AHVRPrimeResponse

namespace AHVR

open PrimeReconstruction

/-- The ordinary xi specialization uses the principal witness already constructed in AHVR. -/
theorem principal_zeroCountingMeasure_from_continuedPrimePowers :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) :=
  zeroCountingMeasure_from_continuedPrimePowers_of_witness _
    DirichletCharacter.isPrimitive_one_level_one principal_character_ahvr

end AHVR
