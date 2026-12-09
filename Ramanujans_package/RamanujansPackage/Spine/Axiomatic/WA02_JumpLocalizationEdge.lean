import RamanujansPackage.Spine.Axiomatic.WA01_CompactDualityEdge

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Axiomatic

/-- WA02 receiver edge. The literal jump residual, oscillatory lower bound
and integrability are the explicit JumpAnalysis input. -/
axiom WA02_LOCAL_L1_TO_COEFFICIENT_BOUND
    (D : RSData) (I : SafeInterval D) (J : JumpAnalysis D I) :
    RSLocalL1At D I → RSCoefficientBound D

theorem WA02_FAMILY_COEFFICIENT_BOUND
    (F : RSFamily) (I : ∀ π : F.Representation, SafeInterval (F.datum π))
    (J : ∀ π : F.Representation, JumpAnalysis (F.datum π) (I π))
    (h : RSLocalL1Bound F) :
    ∀ π : F.Representation, RSCoefficientBound (F.datum π) :=
  fun π => WA02_LOCAL_L1_TO_COEFFICIENT_BOUND
    (F.datum π) (I π) (J π) (h π (I π))

end RamanujansPackage.Axiomatic
