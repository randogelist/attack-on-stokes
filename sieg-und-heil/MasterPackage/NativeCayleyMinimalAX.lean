import MasterPackage.SectorIdentityMinimal
import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

namespace MasterPackage.NativeCayleyMinimalAX

open LanglandsAssembly
open SectorIdentityMinimal

/-!
# Native Cayley minimal AX carrier

`NativeTRCMForwardClosure.NativeCayley` already proves every field required by
`ATierGrandRHStructural.IdentityPackage`.  The construction is geometric and
independent of the literature-conditional TR/CM theorem later in that module.

This adapter uses the native identity package directly, replacing the visible
`ATierGrandRHStructural.cayleyAxiomEndpointPackage` in the registered minimal
MASTER_PACKAGE carrier.
-/

/-- Minimal AX carrier backed by the native Cayley construction. -/
def NATIVE_CAYLEY_MINIMAL_AX_INPUTS : MinimalAXInputs where
  AX_CAYLEY_STRUCTURAL :=
    NativeTRCMForwardClosure.nativeCayleyIdentityPackage

/-- The selected structural identity object is definitionally the native one. -/
theorem native_cayley_endpoint_eq :
    NATIVE_CAYLEY_MINIMAL_AX_INPUTS.AX_CAYLEY_STRUCTURAL =
      NativeTRCMForwardClosure.nativeCayleyIdentityPackage := by
  rfl

#print axioms LanglandsAssembly.NativeTRCMForwardClosure.nativeCayleyIdentityPackage
#print axioms MasterPackage.NativeCayleyMinimalAX.NATIVE_CAYLEY_MINIMAL_AX_INPUTS

end MasterPackage.NativeCayleyMinimalAX
