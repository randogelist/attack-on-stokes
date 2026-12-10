import TheEndOfRH.Providers.Arithmetic

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RHAX06: literal abelian Dedekind product for every primitive Dirichlet
factor. Classical arithmetic data, not a Dirichlet GRH assertion. -/
axiom RHAX06_CYCLOTOMIC_FACTORIZATION : CyclotomicFactorizationSupply

end TheEndOfRH.RHAxioms
