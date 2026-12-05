import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.ExistingEndpoints

open LanglandsAssembly

/-- Reuse the existing literal, premise-free standing hypothesis. -/
abbrev sharpAHVRPNT : AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  AHVRPNTSharpCutoff.ahvrpntUnconditional

abbrev principalAHVR : ATierableAxiomEndpoints.PrincipalAHVREndpoint :=
  ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT

abbrev principalAHVRPNT : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint :=
  ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

abbrev hxy : ATierableAxiomEndpoints.HXYEndpointPackage :=
  ATierableAxiomEndpoints.A_TIERABLE_HXY_ENDPOINT

abbrev cayley : ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  ATierableAxiomEndpoints.A_TIERABLE_CAYLEY_CLOSURE_ENDPOINT

abbrev dirichletIdentities : ATierableAxiomEndpoints.DirichletGRHIdentityEndpoint :=
  ATierableAxiomEndpoints.A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT

abbrev hvrResolvent : ATierableAxiomEndpoints.HVRResolventEndpoint :=
  ATierableAxiomEndpoints.A_TIERABLE_HVR_RESOLVENT_ENDPOINT

abbrev hvrBernstein : ATierableAxiomEndpoints.HVRBernsteinEndpoint :=
  ATierableAxiomEndpoints.A_TIERABLE_HVR_BERNSTEIN_ENDPOINT

end GoldbachConjecture.ExistingEndpoints
