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

/-- AX15: independent one-point projection, not the admitted sharp axiom. -/
theorem MASTER_SEMANTIC_TO_SHARP_AHVRPNT (U : UniversalCompletedLFamily)
    (h : MASTER_CONJECTURE_SEMANTIC U) : SHARP_AHVRPNT :=
  MasterPackage.SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT
    (h .onePoint)

end TheEndOfRH
