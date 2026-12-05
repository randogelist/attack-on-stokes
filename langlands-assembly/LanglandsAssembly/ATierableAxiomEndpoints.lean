import LanglandsAssembly.ATierCayley
import LanglandsAssembly.ATierGrandRHStructural
import LanglandsAssembly.ATierHXY
import LanglandsAssembly.ATierableDirichletGRHIdentities
import LanglandsAssembly.DedekindGrandRHBridge
import LanglandsAssembly.NativeEndpoints

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ATierableAxiomEndpoints

/-!
# Copied A-Tierable axiom endpoint registry

This module copies the exact compiler-facing endpoint types already used by the
project into one explicitly classified axiom layer.  `A-Tierable` is metadata
about the intended proof-recovery route; it is not evidence promotion.  Every
inhabitant declared here remains visible in the kernel axiom audit.

`GRAND_RH_PLUS` is deliberately absent: it is the target to be derived, not an
admitted A-Tierable input.
-/

/-- Exact copied endpoint type for the QQRH package. -/
abbrev QQRHEndpoint := QQRHIdentification

/-- Exact copied endpoint type for HVR Bernstein growth. -/
abbrev HVRBernsteinEndpoint := HVRBernsteinGrowth

/-- Exact copied endpoint type for the positive HVR resolvent. -/
abbrev HVRResolventEndpoint := HVRPositiveResolvent

/-- Exact copied endpoint type for the principal AHVR construction. -/
abbrev PrincipalAHVREndpoint := PrincipalAHVR

/-- Exact copied endpoint type for principal AHVRPNT reconstruction. -/
abbrev PrincipalAHVRPNTEndpoint := PrincipalAHVRPNT

/-- Exact copied endpoint type for the Dirichlet-GRH identity atlas. -/
abbrev DirichletGRHIdentityEndpoint :=
  ATierableDirichletGRHIdentities.IdentityPackage

/-- Exact copied endpoint type for a selected Dedekind family. -/
abbrev DedekindRHEndpoint (K : DedekindFamily) : Prop :=
  DEDEKIND_RH K

/--
Copied H_XY public root.  Its fields are the exact external predicates and the
four-way theorem root already exposed by `ATierHXY`.
-/
structure HXYEndpointPackage where
  hxy : ℕ → ℕ → Prop
  banachExt : Prop
  hilbertRep : Prop
  holExt : Prop
  equivalences :
    (∀ X Y : ℕ, hxy X Y ↔ _root_.RiemannHypothesis) ∧
    (_root_.RiemannHypothesis ↔ banachExt) ∧
    (_root_.RiemannHypothesis ↔ hilbertRep) ∧
    (_root_.RiemannHypothesis ↔ holExt)

/-- Exact copied H_XY package backed by the existing external declarations. -/
def hxyEndpointPackage : HXYEndpointPackage where
  hxy := ATierHXY.HXY
  banachExt := ATierHXY.BanachExt
  hilbertRep := ATierHXY.HilbertRep
  holExt := ATierHXY.HolExt
  equivalences := ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES

/--
Copied Cayley RH-equivalence atlas.  This packages the exact four external
criteria and their established common-RH equivalence.
-/
structure CayleyClosureEndpointPackage where
  golPhiZeroLoss : Prop
  zetaZeroLoss : Prop
  golPhiSaturation : Prop
  golPhiUnitEnergyPreservation : Prop
  equivalences :
    (golPhiZeroLoss ↔ _root_.RiemannHypothesis) ∧
    (zetaZeroLoss ↔ _root_.RiemannHypothesis) ∧
    (golPhiSaturation ↔ _root_.RiemannHypothesis) ∧
    (golPhiUnitEnergyPreservation ↔ _root_.RiemannHypothesis)

/-- Exact copied Cayley closure package backed by `ATierCayley`. -/
def cayleyClosureEndpointPackage : CayleyClosureEndpointPackage where
  golPhiZeroLoss := ATierCayley.GolPhiCayleyZeroLoss
  zetaZeroLoss := ATierCayley.ZetaCayleyZeroLoss
  golPhiSaturation := ATierCayley.GolPhiCayleySaturation
  golPhiUnitEnergyPreservation :=
    ATierCayley.GolPhiCayleyUnitEnergyPreservation
  equivalences := ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS

/-- Exact named structural Cayley package already admitted by the project. -/
abbrev CayleyStructuralEndpointPackage :=
  ATierGrandRHStructural.CayleyAxiomEndpointPackage

/-- Its exact pointwise identity endpoint. -/
abbrev CayleyStructuralEndpoint :=
  ATierGrandRHStructural.IdentityPackage

/-- Reuse the single existing Cayley package axiom; do not introduce a duplicate. -/
abbrev cayleyStructuralEndpointPackage : CayleyStructuralEndpointPackage :=
  ATierGrandRHStructural.cayleyAxiomEndpointPackage

/-- Exact identities projected from the registered Cayley package. -/
abbrev cayleyStructuralEndpoint : CayleyStructuralEndpoint :=
  cayleyStructuralEndpointPackage.endpoint

/-- Reuse the single Dirichlet-GRH identity adapter; do not duplicate it. -/
def dirichletGRHIdentityEndpoint : DirichletGRHIdentityEndpoint :=
  ATierableDirichletGRHIdentities.A_TIERABLE_DIRICHLET_GRH_IDENTITIES

/-- Selected-family Dedekind-RH axiom package. -/
structure DedekindRHAxiomEndpointPackage where
  family : DedekindFamily
  endpoint : DedekindRHEndpoint family

/-- The five copied project endpoint inhabitants, explicitly marked as axioms. -/
axiom qqrhEndpoint : QQRHEndpoint
axiom hvrBernsteinEndpoint : HVRBernsteinEndpoint
axiom hvrResolventEndpoint : HVRResolventEndpoint
axiom principalAHVREndpoint : PrincipalAHVREndpoint
axiom principalAHVRPNTEndpoint : PrincipalAHVRPNTEndpoint

/-- Selected Dedekind family and its RH endpoint, explicitly marked as an axiom. -/
axiom dedekindRHEndpointPackage : DedekindRHAxiomEndpointPackage

/--
The complete A-Tierable input registry.  It contains only inputs; in particular,
there is no `GRAND_RH_PLUS` inhabitant and no Dedekind-to-Langlands reduction.
The Dirichlet-GRH package contains identities and frontier equivalences, but no
inhabitant of the RH-to-GRH frontier.
-/
structure AxiomEndpointBatch where
  qqrh : QQRHEndpoint
  hvrBernstein : HVRBernsteinEndpoint
  hvrResolvent : HVRResolventEndpoint
  principalAHVR : PrincipalAHVREndpoint
  principalAHVRPNT : PrincipalAHVRPNTEndpoint
  hxy : HXYEndpointPackage
  cayleyClosure : CayleyClosureEndpointPackage
  cayleyStructural : CayleyStructuralEndpointPackage
  dirichletGRH : DirichletGRHIdentityEndpoint
  dedekindRH : DedekindRHAxiomEndpointPackage

/-- Concrete copied registry assembled from the visible endpoint axioms. -/
def endpointBatch : AxiomEndpointBatch where
  qqrh := qqrhEndpoint
  hvrBernstein := hvrBernsteinEndpoint
  hvrResolvent := hvrResolventEndpoint
  principalAHVR := principalAHVREndpoint
  principalAHVRPNT := principalAHVRPNTEndpoint
  hxy := hxyEndpointPackage
  cayleyClosure := cayleyClosureEndpointPackage
  cayleyStructural := cayleyStructuralEndpointPackage
  dirichletGRH := dirichletGRHIdentityEndpoint
  dedekindRH := dedekindRHEndpointPackage

/-- Public witness for the complete copied A-Tierable axiom layer. -/
theorem A_TIERABLE_AXIOM_ENDPOINT_BATCH :
    Nonempty AxiomEndpointBatch :=
  ⟨endpointBatch⟩

/-- Public exact endpoint projections for downstream packages. -/
def A_TIERABLE_QQRH_ENDPOINT : QQRHEndpoint := endpointBatch.qqrh

def A_TIERABLE_HVR_BERNSTEIN_ENDPOINT : HVRBernsteinEndpoint :=
  endpointBatch.hvrBernstein

def A_TIERABLE_HVR_RESOLVENT_ENDPOINT : HVRResolventEndpoint :=
  endpointBatch.hvrResolvent

def A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT : PrincipalAHVREndpoint :=
  endpointBatch.principalAHVR

def A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT : PrincipalAHVRPNTEndpoint :=
  endpointBatch.principalAHVRPNT

def A_TIERABLE_HXY_ENDPOINT : HXYEndpointPackage := endpointBatch.hxy

def A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT : CayleyClosureEndpointPackage :=
  endpointBatch.cayleyClosure

def A_TIERABLE_CAYLEY_STRUCTURAL_ENDPOINT :
    CayleyStructuralEndpointPackage :=
  endpointBatch.cayleyStructural

def A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT :
    DirichletGRHIdentityEndpoint :=
  endpointBatch.dirichletGRH

theorem A_TIERABLE_DEDEKIND_RH_ENDPOINT :
    DedekindRHEndpoint endpointBatch.dedekindRH.family :=
  endpointBatch.dedekindRH.endpoint

end ATierableAxiomEndpoints
end LanglandsAssembly
