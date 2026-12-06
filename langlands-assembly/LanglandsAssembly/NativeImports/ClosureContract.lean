import LanglandsAssembly.NativeImports.Universal

/-!
# Strict parameterized closure contract

A strict investigation package stores only explicit forward bridge conditions
and a theorem deriving the complete Universal/Grand consequence record from an
explicit Dedekind-RH proof.  No selected family or endpoint inhabitant is
stored here.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open PotentiallyATierableUniversalClosure

/-- Research package with every unresolved construction isolated in explicit
forward conditions. -/
structure InvestigationPackage (A : IdentityPackage) where
  conditions : ConditionalFormalClosureConditions A
  derive :
    DEDEKIND_RH conditions.dedekindFamily →
      UniversalFormalProperties
        A conditions.universalFamily conditions.langlandsFamily

namespace InvestigationPackage

/-- Any explicit forward-condition object canonically yields a strict
investigation package. -/
def ofConditions
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) :
    InvestigationPackage A where
  conditions := C
  derive := DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES C

end InvestigationPackage

/-- Construct the complete formal property record from a strict package and an
explicit Dedekind-RH proof. -/
theorem INVESTIGATION_PACKAGE_FORMAL_PROPERTIES
    {A : IdentityPackage}
    (P : InvestigationPackage A)
    (hDedekind : DEDEKIND_RH P.conditions.dedekindFamily) :
    UniversalFormalProperties
      A P.conditions.universalFamily P.conditions.langlandsFamily :=
  P.derive hDedekind

/-- Project Universal-RH-plus from the strict package. -/
theorem INVESTIGATION_PACKAGE_TO_UNIVERSAL_RH_PLUS
    {A : IdentityPackage}
    (P : InvestigationPackage A)
    (hDedekind : DEDEKIND_RH P.conditions.dedekindFamily) :
    UNIVERSAL_RH_PLUS P.conditions.universalFamily :=
  (P.derive hDedekind).universalRHPlus

/-- Project Grand-RH-plus from the strict package. -/
theorem INVESTIGATION_PACKAGE_TO_GRAND_RH_PLUS
    {A : IdentityPackage}
    (P : InvestigationPackage A)
    (hDedekind : DEDEKIND_RH P.conditions.dedekindFamily) :
    GRAND_RH_PLUS P.conditions.langlandsFamily :=
  (P.derive hDedekind).grand.grandRHPlus

/-- Project all-slope family QQRH from the strict package. -/
theorem INVESTIGATION_PACKAGE_TO_ALL_SLOPE_QQRH
    {A : IdentityPackage}
    (P : InvestigationPackage A)
    (hDedekind : DEDEKIND_RH P.conditions.dedekindFamily) :
    FamilyAllSlopeQQRH P.conditions.langlandsFamily :=
  (P.derive hDedekind).grand.allSlopeQQRH

/-- Project universal Cayley zero loss from the strict package. -/
theorem INVESTIGATION_PACKAGE_TO_UNIVERSAL_CAYLEY_ZERO_LOSS
    {A : IdentityPackage}
    (P : InvestigationPackage A)
    (hDedekind : DEDEKIND_RH P.conditions.dedekindFamily) :
    UniversalCayleyZeroLoss A P.conditions.universalFamily :=
  (P.derive hDedekind).universalCayleyZeroLoss

end LanglandsAssembly.NativeImports
