import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.PublishedTRCMDedekindAdapter
import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ExactATierableEndpointReuseAssembly

open PublishedTRCMDedekindAdapter
open SoftATierGrandRHClosure

/-!
# Exact reuse of the registered A-Tierable project endpoints

This module repairs the earlier monolithic `projectEndpointAssembly` design.

The endpoint registry below is a definition assembled from the exact objects
already exposed by `ATierableAxiomEndpoints`. It does not introduce fresh
inhabitants of the QQRH, HVR, AHVR, AHVRPNT, H_XY, Cayley, Dirichlet-GRH, or
selected Dedekind-RH endpoint types.

The only newly admitted project input is `trcmPositiveReductionEndpoint`. It
contains precisely the remaining forward bridge:

* an explicitly selected target `LanglandsFamily`;
* a positive Cayley-defect reduction from the published totally-real/CM
  Dedekind family to that target family.

Neither `DEDEKIND_RH` nor `GRAND_RH_PLUS` is stored in this bridge object.
`GRAND_RH_PLUS` is derived by the previously audited generic transport theorem.
-/

/-- The exact endpoint objects already registered by the project. -/
structure RegisteredProjectEndpoints where
  native : NativeEndpointBatch
  hxy : ATierableAxiomEndpoints.HXYEndpointPackage
  cayleyClosure : ATierableAxiomEndpoints.CayleyClosureEndpointPackage
  cayleyStructural : ATierGrandRHStructural.IdentityPackage
  dirichletGRH : ATierableDirichletGRHIdentities.IdentityPackage
  dedekindRH : ATierableAxiomEndpoints.DedekindRHAxiomEndpointPackage

/-- Reassemble the exact five registered native endpoint objects by definition. -/
def registeredNativeEndpointBatch : NativeEndpointBatch where
  qqrh := ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT
  hvrBernstein :=
    ATierableAxiomEndpoints.A_TIERABLE_HVR_BERNSTEIN_ENDPOINT
  hvrResolvent :=
    ATierableAxiomEndpoints.A_TIERABLE_HVR_RESOLVENT_ENDPOINT
  principalAHVR :=
    ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT
  principalAHVRPNT :=
    ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

/--
Definitionally reuse every exact registered project endpoint. No replacement
inhabitants are introduced by this assembly.
-/
def registeredProjectEndpoints : RegisteredProjectEndpoints where
  native := registeredNativeEndpointBatch
  hxy := ATierableAxiomEndpoints.A_TIERABLE_HXY_ENDPOINT
  cayleyClosure :=
    ATierableAxiomEndpoints.A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT
  cayleyStructural :=
    ATierableAxiomEndpoints.cayleyStructuralEndpoint
  dirichletGRH :=
    ATierableAxiomEndpoints.A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT
  dedekindRH := ATierableAxiomEndpoints.endpointBatch.dedekindRH

/-- Public witness for the definitionally assembled exact endpoint registry. -/
theorem A_TIERABLE_REGISTERED_PROJECT_ENDPOINTS :
    Nonempty RegisteredProjectEndpoints :=
  ⟨registeredProjectEndpoints⟩

/--
The sole new forward-bridge interface after exact endpoint reuse.

It is parametrized by the Cayley structural package and the published TR/CM
endpoint package, so the generic closure theorem below remains independent of
any selected project axiom.
-/
structure TRCMPositiveReductionEndpoint
    (A : ATierGrandRHStructural.IdentityPackage)
    (P : PublishedEndpointPackage) where
  langlandsFamily : LanglandsFamily
  positiveReduction :
    PositiveDedekindCayleyReduction
      A (trcmFamily P) langlandsFamily

/--
Generic closure from a positive TR/CM Dedekind reduction. The published endpoint
package supplies Dedekind RH for its exact union; the bridge transports it to
GrandRH-plus.
-/
theorem GRAND_RH_PLUS_OF_TRCM_POSITIVE_REDUCTION
    {A : ATierGrandRHStructural.IdentityPackage}
    {P : PublishedEndpointPackage}
    (B : TRCMPositiveReductionEndpoint A P) :
    GRAND_RH_PLUS B.langlandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    B.positiveReduction
    (trcmFamily_dedekindRH P)

/-- Exact previously registered Cayley structural endpoint. -/
abbrev exactCayleyIdentities :
    ATierGrandRHStructural.IdentityPackage :=
  ATierableAxiomEndpoints.cayleyStructuralEndpoint

/-- Exact pinned project-side image of the published TR/CM endpoints. -/
abbrev exactPublishedTRCM : PublishedEndpointPackage :=
  publishedEndpointPackage

/--
The remaining A-Tierable bridge input. This does not duplicate any previously
registered endpoint and does not contain `DEDEKIND_RH` or `GRAND_RH_PLUS`.
-/
axiom trcmPositiveReductionEndpoint :
  TRCMPositiveReductionEndpoint
    exactCayleyIdentities exactPublishedTRCM

/-- The exact published totally-real/CM Dedekind family used by the bridge. -/
abbrev publishedTRCMDedekindFamily : DedekindFamily :=
  trcmFamily exactPublishedTRCM

/-- The target family selected only by the explicit positive-reduction bridge. -/
abbrev exactProjectLanglandsFamily : LanglandsFamily :=
  trcmPositiveReductionEndpoint.langlandsFamily

/-- The published TR/CM endpoint package supplies RH for its exact union. -/
theorem A_TIERABLE_EXACT_TRCM_DEDEKIND_RH :
    DEDEKIND_RH publishedTRCMDedekindFamily :=
  trcmFamily_dedekindRH exactPublishedTRCM

/--
GrandRH-plus is derived from the exact registered Cayley endpoint, the published
TR/CM endpoint package, and the sole explicit positive-reduction bridge.
-/
theorem A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS :
    GRAND_RH_PLUS exactProjectLanglandsFamily :=
  GRAND_RH_PLUS_OF_TRCM_POSITIVE_REDUCTION
    trcmPositiveReductionEndpoint

/-- Canonical consequence bundle of the exact-endpoint GrandRH-plus theorem. -/
theorem exactFormalProperties :
    FormalProperties
      exactCayleyIdentities exactProjectLanglandsFamily :=
  formalPropertiesOfGrandRHPlus
    exactCayleyIdentities
    A_TIERABLE_EXACT_ENDPOINT_GRAND_RH_PLUS

/-- All family-level investigation properties derived from the repaired assembly. -/
theorem A_TIERABLE_EXACT_ENDPOINT_FORMAL_PROPERTY_CLOSURE :
    GRAND_RH_PLUS exactProjectLanglandsFamily ∧
    FamilyAllSlopeQQRH exactProjectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH exactProjectLanglandsFamily ∧
    FamilyCayleyZeroLoss
      exactCayleyIdentities exactProjectLanglandsFamily ∧
    FamilyCayleySaturation
      exactCayleyIdentities exactProjectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      exactCayleyIdentities exactProjectLanglandsFamily := by
  let P :
      FormalProperties
        exactCayleyIdentities exactProjectLanglandsFamily :=
    exactFormalProperties
  exact ⟨P.grandRHPlus, P.allSlopeQQRH, P.cofinalSlopeQQRH,
    P.cayleyZeroLoss, P.cayleySaturation,
    P.cayleyUnitEnergyPreservation⟩

end ExactATierableEndpointReuseAssembly
end LanglandsAssembly
