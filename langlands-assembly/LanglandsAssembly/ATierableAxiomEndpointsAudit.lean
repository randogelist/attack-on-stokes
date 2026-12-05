import LanglandsAssembly.ATierableAxiomEndpoints

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierableAxiomEndpoints

/-- Exact copied project endpoints are available through the classified layer. -/
example : QQRHEndpoint := A_TIERABLE_QQRH_ENDPOINT

example : HVRBernsteinEndpoint := A_TIERABLE_HVR_BERNSTEIN_ENDPOINT

example : HVRResolventEndpoint := A_TIERABLE_HVR_RESOLVENT_ENDPOINT

example : PrincipalAHVREndpoint := A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT

example : PrincipalAHVRPNTEndpoint :=
  A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

example : HXYEndpointPackage := A_TIERABLE_HXY_ENDPOINT

example : CayleyClosureEndpointPackage :=
  A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT

example : CayleyStructuralEndpointPackage :=
  A_TIERABLE_CAYLEY_STRUCTURAL_ENDPOINT

example : DirichletGRHIdentityEndpoint :=
  A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT

example : DedekindRHEndpoint endpointBatch.dedekindRH.family :=
  A_TIERABLE_DEDEKIND_RH_ENDPOINT

example : Nonempty AxiomEndpointBatch :=
  A_TIERABLE_AXIOM_ENDPOINT_BATCH

/- Keep every copied input dependency visible.  `GRAND_RH_PLUS` is absent. -/
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.qqrhEndpoint
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.hvrBernsteinEndpoint
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.hvrResolventEndpoint
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.principalAHVREndpoint
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.principalAHVRPNTEndpoint
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.hxyEndpointPackage
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.cayleyClosureEndpointPackage
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.cayleyStructuralEndpointPackage
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.dirichletGRHIdentityEndpoint
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.identities
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.dedekindRHEndpointPackage
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.endpointBatch
#print axioms LanglandsAssembly.ATierableAxiomEndpoints.A_TIERABLE_AXIOM_ENDPOINT_BATCH

end LanglandsAssembly
