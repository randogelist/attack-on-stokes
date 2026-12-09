import RamanujansPackage.Spine.Axiomatic.WA02_JumpLocalizationEdge

set_option autoImplicit false
noncomputable section
open LanglandsAssembly.PoissonLelongTopLevel

namespace RamanujansPackage.Axiomatic

/-- WA03a receiver edge: coefficient control becomes radial power control
through exact quadratic readout, finite-block recovery and the scale bound. -/
axiom WA03A_COEFFICIENT_BOUND_TO_RADIAL_GROWTH
    (F : RSFamily) (Q : RSQuadraticReadout F)
    (R : SatakeBlockRecovery F) (E : PrimePowerScaleEnvelope) :
    (∀ π : F.Representation, RSCoefficientBound (F.datum π)) →
    ∀ (π : F.Representation) (v : F.Place π),
      SatakeQuarterGrowth (F.satake π v)

/-- WA03b receiver edge: logarithmic power-growth recovery at one packet. -/
axiom WA03B_RADIAL_GROWTH_TO_QUARTER
    (S : SatakeDatum) :
    SatakeQuarterGrowth S →
    ∀ j : Fin S.rank, ‖S.alpha j‖ ≤
      Real.exp (Real.log S.q / 4)

theorem RAMANUJAN_QUARTER_OF_RADIAL_GROWTH
    (F : RSFamily)
    (h : ∀ (π : F.Representation) (v : F.Place π),
      SatakeQuarterGrowth (F.satake π v)) :
    RAMANUJAN_1_4 F :=
  fun π v j => WA03B_RADIAL_GROWTH_TO_QUARTER
    (F.satake π v) (h π v) j

end RamanujansPackage.Axiomatic
