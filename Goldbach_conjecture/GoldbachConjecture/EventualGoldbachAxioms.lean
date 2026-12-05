import GoldbachConjecture.QuarterScaleReceiving

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.EventualGoldbachAxioms

open FiniteCore QuarterScaleArithmetic QuarterScaleReceiving LanglandsAssembly

/-!
Two explicit temporary A-Tierable adapters to B-Tier on-paper identities.
These are not Lean-verified proof imports. The arithmetic certificate and
Universal RH itself remain theorem parameters, and neither is an axiom here.
-/

/-- B-Tier Fourier coefficient extraction plus complementary-arc integration. -/
axiom binaryFourierSplit : BinaryFourierSplit

/-- B-Tier conditional quarter-scale major-arc theorem (not the full
Hardy-Littlewood asymptotic and not a minor-arc estimate). -/
axiom quarterScaleMajorArc_of_primitiveGRH :
  PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate

/-- Exact soft-A candidate; the only nonstandard axioms used by the receiving
chain should be the two visible adapters above. Coverage, RH and the
minor-arc margin remain explicit inputs. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH
    {U : UniversalCompletedLFamily} (hcover : DirichletCoverage U)
    (hRH : UNIVERSAL_RH_PLUS U)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_AND_INPUTS
    hcover hRH binaryFourierSplit quarterScaleMajorArc_of_primitiveGRH hMinor

/-- Stronger quantitative receiving endpoint, before forgetting the margin. -/
theorem GOLDBACH_WEIGHTED_QUARTER_MARGIN_OF_UNIVERSAL_RH
    {U : UniversalCompletedLFamily} (hcover : DirichletCoverage U)
    (hRH : UNIVERSAL_RH_PLUS U)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    QuarterScaleMargin weightedCount :=
  weightedMargin_of_majorArc_and_minorMargin binaryFourierSplit
    (quarterScaleMajorArc_of_primitiveGRH (primitiveGRH_of_universal hcover hRH))
    hMinor

end GoldbachConjecture.EventualGoldbachAxioms
