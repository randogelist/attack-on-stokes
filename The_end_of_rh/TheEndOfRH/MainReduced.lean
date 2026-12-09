import TheEndOfRH.CoreMainReduced
import TheEndOfRH.Implications.MasterV40

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Alternative V40 capstone. The original Main.lean is preserved until the
new endpoint ribs receive matching native evidence. -/
theorem THE_END_OF_RH_DOWNWARDS_CHAIN_REDUCED
    (U : UniversalCompletedLFamily) (F : RHFamilyData)
    (C : ReducedDownwardCoverage U F) (h : MASTER_CONJECTURE U) :
    RHFamilyTreeResults U F.withLiteralDedekind ∧ NATIVE_ARTIN_RH C.nativeArtin :=
  assembleDownwardsReduced U F C
    (MASTER_V40_TO_UNIVERSAL_RH U h)
    (MASTER_V40_TO_SHARP_AHVRPNT U h)

end TheEndOfRH
