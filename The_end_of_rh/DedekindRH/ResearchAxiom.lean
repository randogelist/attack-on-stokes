import DedekindRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.ResearchAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RE_DEDEKIND_RH: the explicitly admitted unconditional research axiom
for the existing literal all-number-field Dedekind RH endpoint.

There is no Universal RH, Master, or other theorem hypothesis. This is a
new assumption in an opt-in research theory, not a proof of Dedekind RH
in ordinary foundations. Its literal statement includes analytic
continuation existence and the open-strip zero-line law. -/
axiom RE_DEDEKIND_RH : ALL_FIELD_DEDEKIND_RH

end TheEndOfRH.ResearchAxioms
