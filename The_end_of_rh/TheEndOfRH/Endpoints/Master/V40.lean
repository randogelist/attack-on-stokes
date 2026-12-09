import TheEndOfRH.Endpoints.Master.Statement
import MasterPackage.ProviderFreeSingleHerglotzV40_uncompiled

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Primary B-Tier root, exactly the existing V40 single-Herglotz law. -/
abbrev MASTER_CONJECTURE (U : UniversalCompletedLFamily) : Prop :=
  MasterPackage.ProviderFreeSingleHerglotzV40.PROVIDER_FREE_SINGLE_HERGLOTZ_ROOT U
    MasterPackage.NativeCayleyMinimalAX.NATIVE_CAYLEY_MINIMAL_AX_INPUTS

end TheEndOfRH
