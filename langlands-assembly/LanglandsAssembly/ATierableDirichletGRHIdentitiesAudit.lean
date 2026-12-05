import LanglandsAssembly.ATierableDirichletGRHIdentities

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierableDirichletGRHIdentities

/-- The selected external adapter contains identities, not an RH or GRH proof. -/
abbrev selectedDirichletIdentities : IdentityPackage :=
  A_TIERABLE_DIRICHLET_GRH_IDENTITIES

/-- The closed Dirichlet-GRH atlas is available propositionally. -/
example :
    (selectedDirichletIdentities.closure.primitiveGRH ↔
      selectedDirichletIdentities.closure.textbookGRH) ∧
    (selectedDirichletIdentities.closure.textbookGRH ↔
      selectedDirichletIdentities.closure.dirichletLZerosOnLine) ∧
    (selectedDirichletIdentities.closure.dirichletLZerosOnLine ↔
      selectedDirichletIdentities.closure.finiteDirichletFactorizationGRH) ∧
    (selectedDirichletIdentities.closure.generalizedDirichletCayleyZeroLoss ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure.generalizedDirichletCayleySaturation ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure
        .generalizedDirichletCayleyUnitEnergyPreservation ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure
        .completedPairSlitThetaCriticalZeroFree ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure
        .completedPairSlitThetaCriticalLogDerivativeTotal ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure
        .completedPairActualCayleyObservableCriticalTotal ↔
      selectedDirichletIdentities.closure.primitiveGRH) ∧
    (selectedDirichletIdentities.closure.primitiveGRH →
      _root_.RiemannHypothesis) :=
  selectedDirichletIdentities.closure.closureAtlas

/-- The open cross-character frontier has several equivalent formulations. -/
example :
    selectedDirichletIdentities.frontier.fourCompletedLFactorsNonzero ↔
      (_root_.RiemannHypothesis →
        selectedDirichletIdentities.closure.primitiveGRH) :=
  selectedDirichletIdentities.frontier
    .fourFactors_iff_rh_implies_primitiveGRH

/-- Once an explicit lift is supplied, RH and primitive Dirichlet GRH coincide. -/
example
    (hLift : selectedDirichletIdentities.frontier.generalizedCayleyLift) :
    _root_.RiemannHypothesis ↔
      selectedDirichletIdentities.closure.primitiveGRH :=
  selectedDirichletIdentities.frontier.nativeRH_iff_primitiveGRH hLift

/- Keep the adapter and theorem-parametric consequences distinct. -/
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.identities
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.A_TIERABLE_DIRICHLET_GRH_IDENTITIES
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.ClosureIdentityPackage.closureAtlas
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.FrontierIdentityPackage.fourFactors_iff_rh_implies_primitiveGRH
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.FrontierIdentityPackage.nativeRH_iff_primitiveGRH

end LanglandsAssembly
