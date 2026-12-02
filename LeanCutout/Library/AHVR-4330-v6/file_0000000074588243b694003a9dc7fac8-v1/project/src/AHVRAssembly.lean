import AHVRPoisson
import AHVRReverse

namespace AHVR

/-- Existence of a normalized diagonal product for the primitive principal character. -/
theorem principal_diagonal_law : CharacterDiagonalLaw (1 : DirichletCharacter ℂ 1) :=
  ⟨_, xiOrdinate, spectrum_summable_of_poisson principal_poisson_identity,
    principal_amplitude_eq_resolvent_product⟩

end AHVR
