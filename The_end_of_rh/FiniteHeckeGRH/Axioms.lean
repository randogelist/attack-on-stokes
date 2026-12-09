import UniversalRH.AxiomaticContext

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RHAX04: exact finite class-field product realization on the literal
Dedekind carrier. The existing receiver derives finite Hecke GRH. -/
axiom RHAX04_CLASS_FIELD_PRODUCT :
  FiniteHeckeDedekindProduct selectedFamilies.dedekind selectedFamilies.finiteHecke

end TheEndOfRH.RHAxioms
