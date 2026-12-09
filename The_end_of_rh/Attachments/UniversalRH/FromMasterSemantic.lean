import TheEndOfRH.Endpoints

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- AX04: project only the intrinsic zero-line sector. -/
theorem MASTER_SEMANTIC_TO_UNIVERSAL_RH (U : UniversalCompletedLFamily)
    (h : MASTER_CONJECTURE_SEMANTIC U) : UNIVERSAL_RH U :=
  MasterPackage.SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
    MasterPackage.NativeCayleyMinimalAX.NATIVE_CAYLEY_MINIMAL_AX_INPUTS.AX_CAYLEY_STRUCTURAL
    U (h .zeroLine)

end TheEndOfRH
