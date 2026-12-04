/-!
# B-Tier Lean Tree Mirror: core indices and goal graph

This module records the reparsed MMSM goal without asserting any PDE theorem.
The final target ranges over every finite dimension at least two, both native
domains, and every positive viscosity supplied by an application.
-/

set_option autoImplicit false

namespace BTierLeanTreeMirror

inductive Domain where
  | torus
  | wholeSpace
deriving DecidableEq, Repr

structure Case where
  dimension : Nat
  dimensionAtLeastTwo : 2 ≤ dimension
  domain : Domain

/-- The mirror does not choose a concrete scalar implementation for viscosity. -/
structure ParameterSystem where
  Viscosity : Type
  positive : Viscosity → Prop

structure PositiveViscosity (P : ParameterSystem) where
  value : P.Viscosity
  isPositive : P.positive value

/-- The two clauses of the MMSM frontier at one dimension/domain/viscosity. -/
structure FrontierClaim where
  soundness : Prop
  fullMass : Prop

/-- The final cell claim is exact readout soundness together with probability one. -/
def FrontierClaim.Holds (G : FrontierClaim) : Prop :=
  G.soundness ∧ G.fullMass

/-- Objects shared by the window and action routes. -/
structure CommonGoals where
  fixedLaw : Prop
  completedMeasurability : Prop
  selectedReadoutSound : Prop

structure CommonEvidence (G : CommonGoals) where
  fixedLaw : G.fixedLaw
  completedMeasurability : G.completedMeasurability
  selectedReadoutSound : G.selectedReadoutSound

/-- The 21 paper nodes after reparsing the Major, Mejor and Major-Major chains. -/
inductive NodeId where
  | commonObjects
  | fixedGaussian
  | stokesCoordinates
  | exactSoundReadout
  | finiteChartSections
  | horizonRestriction
  | selectedGlobalRealization
  | almostSureRealization
  | finiteChartMass
  | windowAssembly
  | regularDataOnWindow
  | smoothTangentLieFibres
  | physicalCutoffCriterion
  | fixedLawActionEstimate
  | globalRegularTraceLift
  | physicalAssembly
  | frontier
  | sparseExceptions
  | directedTransfer
  | universalConstructiveAdmission
  | ehrenfestWitness
deriving DecidableEq, Repr

/-- `all` means every listed node is needed. `oneOf` records alternative routes. -/
inductive Requirement where
  | all (nodes : List NodeId)
  | oneOf (routes : List (List NodeId))
deriving Repr

/-- Canonical dependency relation of the reparsed B-Tier goal tree. -/
def NodeId.requirement : NodeId → Requirement
  | .commonObjects => .all []
  | .fixedGaussian => .all [.commonObjects]
  | .stokesCoordinates => .all [.commonObjects]
  | .exactSoundReadout => .all [.commonObjects, .stokesCoordinates]
  | .finiteChartSections => .all [.commonObjects, .exactSoundReadout]
  | .horizonRestriction => .all [.commonObjects, .exactSoundReadout]
  | .selectedGlobalRealization =>
      .all [.commonObjects, .exactSoundReadout, .horizonRestriction]
  | .almostSureRealization =>
      .all [.fixedGaussian, .finiteChartSections, .horizonRestriction]
  | .finiteChartMass => .all [.fixedGaussian, .finiteChartSections]
  | .windowAssembly =>
      .oneOf [
        [.exactSoundReadout, .finiteChartSections, .horizonRestriction,
          .selectedGlobalRealization, .finiteChartMass],
        [.exactSoundReadout, .finiteChartSections, .horizonRestriction,
          .almostSureRealization, .finiteChartMass]
      ]
  | .regularDataOnWindow => .all [.stokesCoordinates, .exactSoundReadout]
  | .smoothTangentLieFibres =>
      .all [.stokesCoordinates, .exactSoundReadout, .regularDataOnWindow]
  | .physicalCutoffCriterion => .all [.commonObjects]
  | .fixedLawActionEstimate => .all [.fixedGaussian, .physicalCutoffCriterion]
  | .globalRegularTraceLift =>
      .oneOf [
        [.fixedGaussian, .exactSoundReadout],
        [.fixedGaussian, .exactSoundReadout, .horizonRestriction,
          .selectedGlobalRealization, .regularDataOnWindow]
      ]
  | .physicalAssembly =>
      .all [.exactSoundReadout, .physicalCutoffCriterion,
        .fixedLawActionEstimate, .globalRegularTraceLift]
  | .frontier => .oneOf [[.windowAssembly], [.physicalAssembly]]
  | .sparseExceptions => .all [.frontier]
  | .directedTransfer => .all [.fixedGaussian, .physicalCutoffCriterion]
  | .universalConstructiveAdmission => .all [.regularDataOnWindow]
  | .ehrenfestWitness => .all [.physicalCutoffCriterion, .smoothTangentLieFibres]

/-- Stable presentation order. Numeric order is not itself mathematical evidence. -/
def allNodes : List NodeId := [
  .commonObjects,
  .fixedGaussian,
  .stokesCoordinates,
  .exactSoundReadout,
  .finiteChartSections,
  .horizonRestriction,
  .selectedGlobalRealization,
  .almostSureRealization,
  .finiteChartMass,
  .windowAssembly,
  .regularDataOnWindow,
  .smoothTangentLieFibres,
  .physicalCutoffCriterion,
  .fixedLawActionEstimate,
  .globalRegularTraceLift,
  .physicalAssembly,
  .frontier,
  .sparseExceptions,
  .directedTransfer,
  .universalConstructiveAdmission,
  .ehrenfestWitness
]

/-- Nodes outside the load-bearing MMSM closure remain visible but lateral. -/
def NodeId.loadBearing : NodeId → Bool
  | .smoothTangentLieFibres => false
  | .directedTransfer => false
  | .universalConstructiveAdmission => false
  | .ehrenfestWitness => false
  | _ => true

/-- The MMSM capstone in the mirrored tree. -/
def finalGoal : NodeId := .frontier

end BTierLeanTreeMirror
