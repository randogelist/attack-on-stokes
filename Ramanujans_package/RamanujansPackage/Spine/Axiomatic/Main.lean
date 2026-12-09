import RamanujansPackage.Spine.Axiomatic.WA03_SatakeRecoveryEdges

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Axiomatic

/-!
Explicit axiom-assisted proof-of-wiring target, not a strict or certified
theorem. The five individual receiver edges are axioms by user direction.
The mathematical provider premises remain visible in the theorem type.
-/

/-- Family-specific open inputs, rather than global axioms over arbitrary
coefficient sequences. No final conclusion is a field. -/
structure BridgeInputs (F : RSFamily) where
  WX01 : DirichletRSTestTransport F
  WA01 : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
    RSCompactDuality (F.datum π) I
  interval : ∀ π : F.Representation, SafeInterval (F.datum π)
  WA02 : ∀ π : F.Representation, JumpAnalysis (F.datum π) (interval π)
  AX02 : RSQuadraticReadout F
  WA03Block : SatakeBlockRecovery F
  WA03Scale : PrimePowerScaleEnvelope

/-- All intermediate nodes, with their actual types, after the starting
AHVRPNT premise and bridge inputs have been supplied. -/
structure SpineNodes (F : RSFamily) : Prop where
  weakTests : RSWeakTestBound F
  localL1 : RSLocalL1Bound F
  coefficient : ∀ π : F.Representation, RSCoefficientBound (F.datum π)
  radialGrowth : ∀ (π : F.Representation) (v : F.Place π),
    SatakeQuarterGrowth (F.satake π v)
  quarter : RAMANUJAN_1_4 F

theorem AXIOMATIC_SPINE_NODES
    (F : RSFamily) (B : BridgeInputs F) (h : AHVRPNT) :
    SpineNodes F := by
  have hw : RSWeakTestBound F :=
    WX01_AHVRPNT_TO_WEAK_TEST_BOUND F B.WX01 h
  have hl : RSLocalL1Bound F :=
    WA01_WEAK_TEST_BOUND_TO_LOCAL_L1 F B.WA01 hw
  have hc : ∀ π : F.Representation, RSCoefficientBound (F.datum π) :=
    WA02_FAMILY_COEFFICIENT_BOUND F B.interval B.WA02 hl
  have hr : ∀ (π : F.Representation) (v : F.Place π),
      SatakeQuarterGrowth (F.satake π v) :=
    WA03A_COEFFICIENT_BOUND_TO_RADIAL_GROWTH
      F B.AX02 B.WA03Block B.WA03Scale hc
  exact ⟨hw, hl, hc, hr, RAMANUJAN_QUARTER_OF_RADIAL_GROWTH F hr⟩

/-- The selected local target: no downstream Satake inputs are needed. -/
theorem AHVRPNT_RS_SPECIALISATION_EDGE_CLOSURE
    (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    AHVRPNT_RS_SPECIALISATION F :=
  AHVRPNT_RS_SPECIALISATION_AXIOMATIC F W P

/-- Full logical closure from the admitted edge axioms and explicit data.
Neither AHVRPNT nor either target is postulated as a new axiom. -/
theorem RAMANUJAN_AX_WA_WX_AXIOMATIC_CLOSURE
    (F : RSFamily) (B : BridgeInputs F) :
    AHVRPNT → RSLocalL1Bound F ∧ RAMANUJAN_1_4 F := by
  intro h
  let N := AXIOMATIC_SPINE_NODES F B h
  exact ⟨N.localL1, N.quarter⟩

end RamanujansPackage.Axiomatic
