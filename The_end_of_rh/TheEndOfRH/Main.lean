import TheEndOfRH.Endpoints
import TheEndOfRH.CoreMain
import TheEndOfRH.Implications.MasterV40

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- THE END OF RH: the exact V40 Master-conjecture, with explicit structural
coverage, implies all indexed downward RH-family endpoints.
No RH-family target is assumed and no converse is sought.
Prepared source only; V40 donor and this theorem need a native work check. -/
theorem THE_END_OF_RH_DOWNWARDS_CHAIN (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (h : MASTER_CONJECTURE U) : RHFamilyTreeResults U F :=
  assembleDownwards U F C
    (MASTER_V40_TO_UNIVERSAL_RH U h)
    (MASTER_V40_TO_SHARP_AHVRPNT U h)

end TheEndOfRH
