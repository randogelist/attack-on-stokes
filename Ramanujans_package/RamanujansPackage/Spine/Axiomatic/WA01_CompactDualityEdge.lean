import RamanujansPackage.Spine.Axiomatic.WX01_WeakTestEdge

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Axiomatic

/-- WA01 receiver edge. A compact-duality provider remains explicit; the
Banach--Steinhaus proof is retained in the strict branch of the spine. -/
axiom WA01_WEAK_TEST_BOUND_TO_LOCAL_L1
    (F : RSFamily)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    RSWeakTestBound F → RSLocalL1Bound F

/-- Primary frozen endpoint assembled from the two individual edge axioms.
Neither the target nor a global theorem inhabitant is declared as an axiom. -/
theorem AHVRPNT_RS_SPECIALISATION_AXIOMATIC
    (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    AHVRPNT_RS_SPECIALISATION F :=
  fun h => WA01_WEAK_TEST_BOUND_TO_LOCAL_L1 F P
    (WX01_AHVRPNT_TO_WEAK_TEST_BOUND F W h)

end RamanujansPackage.Axiomatic
