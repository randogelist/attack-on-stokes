import LanglandsAssembly.SoftATierClosureContract
import LanglandsAssembly.SoftATierGrandRHInvestigation

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierUniversalInvestigation

open ATierGrandRHStructural

/-!
# Proof-carrying Soft A-Tier Universal investigation surface

This module turns the existing forward closure conditions into a reusable
proof-carrying investigation certificate.

The surface itself exists before any RH proposition is supplied.  A certificate
is produced only after an explicit `DEDEKIND_RH` argument.  It records the two
forward bridge mechanisms, the intermediate Grand certificate, the Universal
Cayley endpoint, and the complete formal-property bundle.  No direct
`GRAND_RH_PLUS` or `UNIVERSAL_RH_PLUS` axiom is added.
-/

/-- The exact forward-condition type used by the Soft A-Tier closure. -/
abbrev ForwardConditions (A : IdentityPackage) :=
  PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions A

/-- Recover the Grand-level positive-reduction route from the full forward data. -/
def grandRouteOfConditions
    {A : IdentityPackage} (C : ForwardConditions A) :
    SoftATierGrandRHInvestigation.ForwardRoute
      A C.dedekindFamily C.langlandsFamily :=
  .positiveReduction C.positiveDedekindReduction

/-- Recover the Grand-level investigation conditions without adding a premise. -/
def grandConditionsOfConditions
    {A : IdentityPackage} (C : ForwardConditions A) :
    SoftATierGrandRHInvestigation.InvestigationConditions A where
  dedekindFamily := C.dedekindFamily
  langlandsFamily := C.langlandsFamily
  route := grandRouteOfConditions C

/--
A proof-carrying certificate for further investigation.  The certificate is
conditional on `sourceRH`; its other fields are derived through the visible
forward bridge data.
-/
structure InvestigationCertificate
    (A : IdentityPackage) (C : ForwardConditions A) where
  sourceRH : DEDEKIND_RH C.dedekindFamily
  grandCertificate :
    SoftATierGrandRHInvestigation.InvestigationCertificate
      A C.dedekindFamily C.langlandsFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      A C.langlandsFamily C.universalFamily
  universalRHPlus : UNIVERSAL_RH_PLUS C.universalFamily
  universalCayleyZeroLoss :
    UniversalCayleyZeroLoss A C.universalFamily
  formalProperties :
    SoftATierUniversalClosure.FormalProperties
      A C.universalFamily C.langlandsFamily

/-- Construct the complete certificate from explicit bridge data and Dedekind RH. -/
def certificateOfConditions
    {A : IdentityPackage} (C : ForwardConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    InvestigationCertificate A C := by
  let P :
      SoftATierUniversalClosure.FormalProperties
        A C.universalFamily C.langlandsFamily :=
    SoftATierUniversalClosure.formalPropertiesOfConditions C hDedekind
  exact
    { sourceRH := hDedekind
      grandCertificate :=
        SoftATierGrandRHInvestigation.certificateOfConditions
          (grandConditionsOfConditions C) hDedekind
      grandToUniversalTransport := C.grandToUniversalTransport
      universalRHPlus := P.universalRHPlus
      universalCayleyZeroLoss := P.universalCayleyZeroLoss
      formalProperties := P }

/--
A replaceable investigation surface.  It stores only the forward conditions and
the conditional certificate constructor; it stores no RH inhabitant.
-/
structure InvestigationSurface (A : IdentityPackage) where
  conditions : ForwardConditions A
  derive :
    DEDEKIND_RH conditions.dedekindFamily →
      InvestigationCertificate A conditions

/-- Every explicit forward-condition object canonically yields a surface. -/
def InvestigationSurface.ofConditions
    {A : IdentityPackage} (C : ForwardConditions A) :
    InvestigationSurface A where
  conditions := C
  derive := certificateOfConditions C

/-- Generic conditional certificate endpoint for replacement constructions. -/
theorem SOFT_A_TIER_UNIVERSAL_CERTIFICATE_OF_CONDITIONS
    {A : IdentityPackage} (C : ForwardConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      InvestigationCertificate A C :=
  certificateOfConditions C

/-- The copied Cayley identity endpoint used by the selected surface. -/
abbrev cayleyIdentities : IdentityPackage :=
  SoftATierClosureContract.cayleyIdentities

/-- The selected surface uses exactly the registered forward conditions. -/
def selectedInvestigationSurface : InvestigationSurface cayleyIdentities :=
  InvestigationSurface.ofConditions
    PotentiallyATierableUniversalClosure.
      selectedConditionalFormalClosureConditions

/-- The selected surface exists without asserting Dedekind RH. -/
theorem SOFT_A_TIER_UNIVERSAL_INVESTIGATION_SURFACE :
    Nonempty (InvestigationSurface cayleyIdentities) :=
  ⟨selectedInvestigationSurface⟩

/-- The selected proof-carrying certificate, still conditional on Dedekind RH. -/
theorem SOFT_A_TIER_UNIVERSAL_INVESTIGATION_CERTIFICATE
    (hDedekind :
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    InvestigationCertificate
      cayleyIdentities
      PotentiallyATierableUniversalClosure.
        selectedConditionalFormalClosureConditions :=
  certificateOfConditions
    PotentiallyATierableUniversalClosure.
      selectedConditionalFormalClosureConditions
    hDedekind

/-- The selected formal-property bundle projected from the certificate. -/
theorem SOFT_A_TIER_UNIVERSAL_INVESTIGATION_PROPERTIES
    (hDedekind :
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    SoftATierUniversalClosure.SelectedFormalProperties :=
  (SOFT_A_TIER_UNIVERSAL_INVESTIGATION_CERTIFICATE hDedekind).formalProperties

end SoftATierUniversalInvestigation
end LanglandsAssembly
