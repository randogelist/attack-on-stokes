import TheEndOfRH.CoreMainCanonical
import TheEndOfRH.Endpoints.UniversalRH.CanonicalSpectralTransport
import TheEndOfRH.Implications.MasterV40

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Alternative V40 capstone: every coverage map is built into the
fixed tagged universal family. It retains all previous named outputs.
The original Main.lean and MainReduced.lean are preserved. -/
theorem THE_END_OF_RH_DOWNWARDS_CHAIN_CANONICAL
    (U : UniversalCompletedLFamily) (F : RHFamilyData)
    (P : CanonicalDownwardProviders F)
    (h : MASTER_CONJECTURE (canonicalDownwardFamily U F)) :
    RHFamilyTreeResults (canonicalDownwardFamily U F) F ∧
      NATIVE_ARTIN_RH P.nativeArtin ∧ UNIVERSAL_RH U :=
  assembleDownwardsCanonical U F P
    (MASTER_V40_TO_UNIVERSAL_RH (canonicalDownwardFamily U F) h)
    (MASTER_V40_TO_SHARP_AHVRPNT (canonicalDownwardFamily U F) h)

end TheEndOfRH
