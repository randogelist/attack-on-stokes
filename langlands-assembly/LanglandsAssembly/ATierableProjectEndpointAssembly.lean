import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.PublishedTRCMDedekindAdapter
import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ATierableProjectEndpointAssembly

open ATierGrandRHStructural
open PublishedTRCMDedekindAdapter
open SoftATierGrandRHClosure

/-!
# A-Tierable project endpoint axiom assembly

This module identifies the exact endpoint interfaces already constructed by the
Langlands branch and collects them in one visible axiom package.

The assembly deliberately contains no field of type `GRAND_RH_PLUS`,
`UNIVERSAL_RH_PLUS`, or an independently assumed RH statement for its target
Langlands family.  Its Dedekind input is the disjoint union of the published
totally-real and CM endpoint families.  Consequently the earlier artificial
`selectedFamilyToPublishedTRCM` matching axiom is not needed here.

The substantive project-side forward endpoint is the positive Cayley-defect
reduction from the published TR/CM Dedekind family to the selected Langlands
family.  Every field is classified as A-Tierable input metadata only; the
single assembly inhabitant remains a visible custom axiom until its fields are
replaced by exact native constructions or pinned external adapters.
-/

/--
The project endpoints relevant to the current Langlands investigation.

The first four fields retain the wider project endpoint register.  The last
four fields are the minimal forward GrandRH closure data:

* structural Cayley identities;
* the two published totally-real/CM Dedekind endpoints;
* the target Langlands family;
* a positive Dedekind-to-Langlands Cayley reduction.
-/
structure ProjectEndpointAssembly where
  native : NativeEndpointBatch
  hxy : ATierableAxiomEndpoints.HXYEndpointPackage
  cayleyClosure : ATierableAxiomEndpoints.CayleyClosureEndpointPackage
  dirichletGRH : ATierableDirichletGRHIdentities.IdentityPackage
  cayleyStructural : IdentityPackage
  publishedTRCM : PublishedEndpointPackage
  langlandsFamily : LanglandsFamily
  positiveReduction :
    PositiveDedekindCayleyReduction
      cayleyStructural
      (trcmFamily publishedTRCM)
      langlandsFamily

/--
One explicit A-Tierable axiom assembly.  It replaces the scattered design-stage
Cayley, family-selection, published-endpoint, and positive-reduction placeholders
for this route by a single auditable project input.
-/
axiom projectEndpointAssembly : ProjectEndpointAssembly

/-- Public proposition-level witness for the complete endpoint assembly. -/
theorem A_TIERABLE_PROJECT_ENDPOINT_ASSEMBLY :
    Nonempty ProjectEndpointAssembly :=
  ⟨projectEndpointAssembly⟩

/-- Exact project endpoint projections. -/
def A_TIERABLE_PROJECT_NATIVE_ENDPOINTS : NativeEndpointBatch :=
  projectEndpointAssembly.native

def A_TIERABLE_PROJECT_HXY_ENDPOINT :
    ATierableAxiomEndpoints.HXYEndpointPackage :=
  projectEndpointAssembly.hxy

def A_TIERABLE_PROJECT_CAYLEY_CLOSURE_ENDPOINT :
    ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  projectEndpointAssembly.cayleyClosure

def A_TIERABLE_PROJECT_DIRICHLET_GRH_ENDPOINT :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  projectEndpointAssembly.dirichletGRH

/-- The structural identities used by the assembled forward closure. -/
abbrev cayleyIdentities : IdentityPackage :=
  projectEndpointAssembly.cayleyStructural

/-- The published totally-real/CM union is the Dedekind family of this assembly. -/
abbrev publishedTRCMDedekindFamily : DedekindFamily :=
  trcmFamily projectEndpointAssembly.publishedTRCM

/-- The target Langlands family selected by the project assembly. -/
abbrev projectLanglandsFamily : LanglandsFamily :=
  projectEndpointAssembly.langlandsFamily

/-- The published TR/CM endpoints natively supply RH for their exact union. -/
theorem A_TIERABLE_PROJECT_TRCM_DEDEKIND_RH :
    DEDEKIND_RH publishedTRCMDedekindFamily :=
  trcmFamily_dedekindRH projectEndpointAssembly.publishedTRCM

/--
The assembled A-Tierable capstone.  `GRAND_RH_PLUS` is derived rather than stored
in the axiom package.
-/
theorem A_TIERABLE_PROJECT_GRAND_RH_PLUS :
    GRAND_RH_PLUS projectLanglandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    projectEndpointAssembly.positiveReduction
    A_TIERABLE_PROJECT_TRCM_DEDEKIND_RH

/-- Complete family-level investigation properties derived from the capstone. -/
def projectFormalProperties :
    FormalProperties cayleyIdentities projectLanglandsFamily :=
  formalPropertiesOfGrandRHPlus
    cayleyIdentities A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- One proposition exposing all derived GrandRH structural endpoints at once. -/
theorem A_TIERABLE_PROJECT_FORMAL_PROPERTY_CLOSURE :
    GRAND_RH_PLUS projectLanglandsFamily ∧
    FamilyAllSlopeQQRH projectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH projectLanglandsFamily ∧
    FamilyCayleyZeroLoss cayleyIdentities projectLanglandsFamily ∧
    FamilyCayleySaturation cayleyIdentities projectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities projectLanglandsFamily := by
  let P : FormalProperties cayleyIdentities projectLanglandsFamily :=
    projectFormalProperties
  exact ⟨P.grandRHPlus, P.allSlopeQQRH, P.cofinalSlopeQQRH,
    P.cayleyZeroLoss, P.cayleySaturation,
    P.cayleyUnitEnergyPreservation⟩

end ATierableProjectEndpointAssembly
end LanglandsAssembly
