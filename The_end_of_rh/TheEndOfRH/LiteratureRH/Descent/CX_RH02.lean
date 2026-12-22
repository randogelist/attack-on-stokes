import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH02 (C : ZeroCover literalDirichletFamily U)
    (hu : UNIVERSAL_RH U) : CX_RH02 :=
  DIRICHLET_GRH_OF_UNIVERSAL_COVER U C hu

#check URH_to_CX_RH02

end TheEndOfRH.LiteratureRH.Descent
