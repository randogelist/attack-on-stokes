import LanglandsAssembly.DirichletGRHIdentityCore

/-!
# Selected external Dirichlet-GRH identity adapter

The axiom-free structures and generic theorem atlas live in
`DirichletGRHIdentityCore`.  This compatibility module contains only the
historical selected external package inhabitant and its public projection.
Strict callers should import `LanglandsAssembly.NativeImports.DirichletGRH`
and supply an explicit identity package.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ATierableDirichletGRHIdentities

/-- Visible external theorem adapter for the recovered project identity roots.
This axiom contains equivalence theorems, not an inhabitant of RH, GRH, or any
frontier proposition. -/
axiom identities : IdentityPackage

/-- Public exact package projection. -/
def A_TIERABLE_DIRICHLET_GRH_IDENTITIES : IdentityPackage :=
  identities

end ATierableDirichletGRHIdentities
end LanglandsAssembly
