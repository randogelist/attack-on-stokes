import RamanujansPackage.Spine.Contracts

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Axiomatic

/-! User-authorized scaffold axiom. The actual Dirichlet-to-RS transport
remains an explicit family-specific premise, not a universal assertion
for arbitrary synthetic RSData. -/

/-- WX01 receiver edge: the open finite-test transport and literal AHVRPNT
supply bounded weak RS test sequences. -/
axiom WX01_AHVRPNT_TO_WEAK_TEST_BOUND
    (F : RSFamily) (W : DirichletRSTestTransport F) :
    AHVRPNT → RSWeakTestBound F

end RamanujansPackage.Axiomatic
