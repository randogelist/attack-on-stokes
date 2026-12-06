import LanglandsAssembly.DirichletGRHIdentityCore

/-!
# Strict parameterized Dirichlet-GRH identity interface

The identity package is an explicit argument.  This module imports the
axiom-free identity core directly; the selected copied package
`ATierableDirichletGRHIdentities.identities` is not in its import graph.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierableDirichletGRHIdentities

/-- Explicit Dirichlet identity package type. -/
abbrev DirichletIdentityPackage := IdentityPackage

/-- Complete closed equivalence atlas from an explicit package. -/
theorem DIRICHLET_GRH_CLOSURE_ATLAS
    (I : DirichletIdentityPackage) :
    (I.closure.primitiveGRH ↔ I.closure.textbookGRH) ∧
    (I.closure.textbookGRH ↔ I.closure.dirichletLZerosOnLine) ∧
    (I.closure.dirichletLZerosOnLine ↔
      I.closure.finiteDirichletFactorizationGRH) ∧
    (I.closure.generalizedDirichletCayleyZeroLoss ↔
      I.closure.primitiveGRH) ∧
    (I.closure.generalizedDirichletCayleySaturation ↔
      I.closure.primitiveGRH) ∧
    (I.closure.generalizedDirichletCayleyUnitEnergyPreservation ↔
      I.closure.primitiveGRH) ∧
    (I.closure.completedPairSlitThetaCriticalZeroFree ↔
      I.closure.primitiveGRH) ∧
    (I.closure.completedPairSlitThetaCriticalLogDerivativeTotal ↔
      I.closure.primitiveGRH) ∧
    (I.closure.completedPairActualCayleyObservableCriticalTotal ↔
      I.closure.primitiveGRH) ∧
    (I.closure.primitiveGRH → _root_.RiemannHypothesis) :=
  I.closure.closureAtlas

/-- An explicit generalized Cayley lift closes RH iff primitive GRH. -/
theorem RH_IFF_PRIMITIVE_DIRICHLET_GRH
    (I : DirichletIdentityPackage)
    (hLift : I.frontier.generalizedCayleyLift) :
    _root_.RiemannHypothesis ↔ I.closure.primitiveGRH :=
  I.frontier.nativeRH_iff_primitiveGRH hLift

/-- The same explicit lift closes RH iff textbook all-character GRH. -/
theorem RH_IFF_TEXTBOOK_DIRICHLET_GRH
    (I : DirichletIdentityPackage)
    (hLift : I.frontier.generalizedCayleyLift) :
    _root_.RiemannHypothesis ↔ I.closure.textbookGRH :=
  I.frontier.nativeRH_iff_textbookGRH hLift

/-- The same explicit lift closes RH iff finite-factorization GRH. -/
theorem RH_IFF_FINITE_DIRICHLET_FACTORIZATION_GRH
    (I : DirichletIdentityPackage)
    (hLift : I.frontier.generalizedCayleyLift) :
    _root_.RiemannHypothesis ↔
      I.closure.finiteDirichletFactorizationGRH :=
  I.frontier.nativeRH_iff_finiteFactorizationGRH hLift

/-- Four completed-factor nonvanishing supplies the explicit generalized lift. -/
theorem GENERALIZED_CAYLEY_LIFT_OF_FOUR_FACTORS
    (I : DirichletIdentityPackage)
    (h : I.frontier.fourCompletedLFactorsNonzero) :
    I.frontier.generalizedCayleyLift :=
  I.frontier.generalizedCayleyLift_of_fourFactors h

/-- Explicit HVR propagation and all three adapters supply the generalized
Cayley lift. -/
theorem GENERALIZED_CAYLEY_LIFT_OF_HVR_PROPAGATION
    (I : DirichletIdentityPackage)
    (hDivisor : I.hvr.divisorDecompositionAdapter)
    (hBase : I.hvr.rhBaseAdapter)
    (hPacket : I.hvr.primitivePacketToGRHAdapter)
    (hPropagation : I.hvr.relativePropagationFromBase) :
    I.frontier.generalizedCayleyLift :=
  I.hvr.relativePropagation_to_generalizedCayleyLift
    hDivisor hBase hPacket hPropagation

end LanglandsAssembly.NativeImports
