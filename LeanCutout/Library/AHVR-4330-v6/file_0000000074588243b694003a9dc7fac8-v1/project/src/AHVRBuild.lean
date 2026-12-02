import AHVRWitness
import AHVRForward
import AHVRODE

namespace AHVR

/-- The all-character forward route explicitly requires the nonprincipal analytic input. -/
theorem arithmeticHilbertVectorResolvent_of_nonprincipal_expansions
    (supply : NonprincipalDivisorSupply) : ArithmeticHilbertVectorResolvent := by
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := primitive_poisson_of_nonprincipal_expansions supply χ hχ
  exact ⟨ι, γ, characterWitness_of_poisson hγ⟩

end AHVR
