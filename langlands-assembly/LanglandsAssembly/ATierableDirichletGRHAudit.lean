import LanglandsAssembly.DirichletDedekindGrandRHChain

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierableDirichletGRHIdentities

/-- The exact copied Dirichlet-GRH identity adapter. -/
abbrev dirichletGRHIdentities :
    ATierableDirichletGRHIdentities.IdentityPackage :=
  A_TIERABLE_DIRICHLET_GRH_IDENTITIES

/-- Primitive and textbook Dirichlet GRH are the same closed node. -/
example :
    dirichletGRHIdentities.closure.primitiveGRH ↔
      dirichletGRHIdentities.closure.textbookGRH :=
  dirichletGRHIdentities.closure.primitiveGRH_iff_textbookGRH

/-- Textbook GRH is equivalent to finite Dirichlet-factorization GRH. -/
example :
    dirichletGRHIdentities.closure.textbookGRH ↔
      dirichletGRHIdentities.closure.finiteDirichletFactorizationGRH :=
  dirichletGRHIdentities.closure.textbookGRH_iff_finiteFactorizationGRH

/-- Every recovered Cayley/analytic closure is tied to primitive GRH. -/
example :
    (dirichletGRHIdentities.closure.generalizedDirichletCayleyZeroLoss ↔
      dirichletGRHIdentities.closure.primitiveGRH) ∧
    (dirichletGRHIdentities.closure.generalizedDirichletCayleySaturation ↔
      dirichletGRHIdentities.closure.primitiveGRH) ∧
    (dirichletGRHIdentities.closure.completedPairActualCayleyObservableCriticalTotal ↔
      dirichletGRHIdentities.closure.primitiveGRH) :=
  ⟨dirichletGRHIdentities.closure.cayleyZeroLoss_iff_primitiveGRH,
    dirichletGRHIdentities.closure.cayleySaturation_iff_primitiveGRH,
    dirichletGRHIdentities.closure.completedPairCayleyTotal_iff_primitiveGRH⟩

/-- The generalized Cayley lift is exactly the missing implication RH -> GRH. -/
example :
    dirichletGRHIdentities.frontier.generalizedCayleyLift ↔
      (_root_.RiemannHypothesis →
        dirichletGRHIdentities.closure.primitiveGRH) :=
  dirichletGRHIdentities.frontier.
    generalizedCayleyLift_iff_rh_implies_primitiveGRH

/-- Cross-Cayley and first-factor formulations expose the same frontier. -/
example :
    (dirichletGRHIdentities.frontier.golPhiCrossCayleyTransfer ↔
      (_root_.RiemannHypothesis →
        dirichletGRHIdentities.closure.primitiveGRH)) ∧
    (dirichletGRHIdentities.frontier.firstCompletedLFactorNonzero ↔
      (_root_.RiemannHypothesis →
        dirichletGRHIdentities.closure.primitiveGRH)) :=
  ⟨dirichletGRHIdentities.frontier.
      golPhiCrossTransfer_iff_rh_implies_primitiveGRH,
    dirichletGRHIdentities.frontier.
      firstFactor_iff_rh_implies_primitiveGRH⟩

/-- HVR relative and global propagation are equivalent before the adapters. -/
example :
    dirichletGRHIdentities.hvr.relativePropagationFromBase ↔
      dirichletGRHIdentities.hvr.globalPropagationFromBase :=
  dirichletGRHIdentities.hvr.relativePropagation_iff_globalPropagation

/-- The complete route is theorem-parametric in the open bridge inhabitants. -/
example
    (A : ATierGrandRHStructural.IdentityPackage)
    (K : DedekindFamily)
    (F : LanglandsFamily)
    (B : DirichletDedekindBridgePackage
      dirichletGRHIdentities.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hLift : dirichletGRHIdentities.frontier.generalizedCayleyLift) :
    RHDirichletDedekindGrandFullEquivalenceChain
      A dirichletGRHIdentities K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
    A dirichletGRHIdentities B C hLift

/- Keep the external identities and every conditional constructor visible. -/
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.identities
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.A_TIERABLE_DIRICHLET_GRH_IDENTITIES
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.ClosureIdentityPackage.closureAtlas
#print axioms LanglandsAssembly.ATierableDirichletGRHIdentities.FrontierIdentityPackage.nativeRH_iff_primitiveGRH
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_GOLPHI_TRANSFER
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_ZETA_TRANSFER
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_FIRST_FACTOR
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_FOUR_FACTORS
#print axioms LanglandsAssembly.FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_HVR_PROPAGATION
#print axioms LanglandsAssembly.RHDirichletDedekindGrandFullEquivalenceChain.nativeRH_iff_grandRHPlus

end LanglandsAssembly
