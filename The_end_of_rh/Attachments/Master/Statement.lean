import MasterPackage.NativeCayleyMinimalAX

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- The exact existing six-sector Master hypothesis, with the native Cayley
carrier. This is the semantic entry, not a new axiom. -/
abbrev MASTER_CONJECTURE_SEMANTIC (U : UniversalCompletedLFamily) : Prop :=
  MasterPackage.SectorIdentityMinimal.MASTER_FORMULATION_AHVR_MINIMAL U
    MasterPackage.NativeCayleyMinimalAX.NATIVE_CAYLEY_MINIMAL_AX_INPUTS

end TheEndOfRH
