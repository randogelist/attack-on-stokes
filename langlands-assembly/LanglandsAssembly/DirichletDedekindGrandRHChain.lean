import LanglandsAssembly.ATierableDirichletGRHIdentities
import LanglandsAssembly.DedekindGrandRHFullChain

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierableDirichletGRHIdentities

/-!
# RH--GRH--Dedekind--GrandRH full candidate route

The Dirichlet identity package supplies all closed equivalences through finite
Dirichlet factorization and isolates the single open RH-to-GRH frontier.  This
module isolates the remaining Dedekind-facing bridges without classifying them
as identities:

* finite Dirichlet factorization <-> cyclotomic Dedekind RH;
* cyclotomic Dedekind RH <-> abelian-over-Q Dedekind RH;
* abelian-over-Q Dedekind RH <-> the selected all-field Dedekind RH node.

The last edge to `GRAND_RH_PLUS` is supplied by the existing complete
Dedekind/Grand chain.  No inhabitant of a frontier or Dedekind bridge is
manufactured here.
-/

/--
The three genuinely Dedekind-facing bridges.  These are B-Tier construction
obligations, not consequences of the Dirichlet identity atlas alone.
-/
structure DirichletDedekindBridgePackage
    (D : ClosureIdentityPackage) (K : DedekindFamily) where
  cyclotomicDedekindRH : Prop
  abelianQDedekindRH : Prop
  finiteFactorization_iff_cyclotomicDedekindRH :
    D.finiteDirichletFactorizationGRH ↔ cyclotomicDedekindRH
  cyclotomicDedekindRH_iff_abelianQDedekindRH :
    cyclotomicDedekindRH ↔ abelianQDedekindRH
  abelianQDedekindRH_iff_allDedekindRH :
    abelianQDedekindRH ↔ DEDEKIND_RH K

/--
The complete eight-node chain requested by the project:

`RH`
  `<-> primitive Dirichlet GRH`
  `<-> textbook all-character Dirichlet GRH`
  `<-> finite Dirichlet-factorization GRH`
  `<-> cyclotomic Dedekind RH`
  `<-> abelian-over-Q Dedekind RH`
  `<-> selected all-field Dedekind RH`
  `<-> GRAND_RH_PLUS`.
-/
structure RHDirichletDedekindGrandFullEquivalenceChain
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    (K : DedekindFamily) (F : LanglandsFamily) : Prop where
  cyclotomicDedekindRH : Prop
  abelianQDedekindRH : Prop
  nativeRH_iff_primitiveGRH :
    _root_.RiemannHypothesis ↔ D.closure.primitiveGRH
  primitiveGRH_iff_textbookGRH :
    D.closure.primitiveGRH ↔ D.closure.textbookGRH
  textbookGRH_iff_finiteFactorizationGRH :
    D.closure.textbookGRH ↔ D.closure.finiteDirichletFactorizationGRH
  finiteFactorizationGRH_iff_cyclotomicDedekindRH :
    D.closure.finiteDirichletFactorizationGRH ↔ cyclotomicDedekindRH
  cyclotomicDedekindRH_iff_abelianQDedekindRH :
    cyclotomicDedekindRH ↔ abelianQDedekindRH
  abelianQDedekindRH_iff_allDedekindRH :
    abelianQDedekindRH ↔ DEDEKIND_RH K
  allDedekindRH_iff_grandRHPlus :
    DEDEKIND_RH K ↔ GRAND_RH_PLUS F

namespace RHDirichletDedekindGrandFullEquivalenceChain

variable {A : ATierGrandRHStructural.IdentityPackage}
  {D : ATierableDirichletGRHIdentities.IdentityPackage}
  {K : DedekindFamily} {F : LanglandsFamily}

/-- Ordinary RH is equivalent to finite Dirichlet-factorization GRH. -/
theorem nativeRH_iff_finiteFactorizationGRH
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    _root_.RiemannHypothesis ↔
      D.closure.finiteDirichletFactorizationGRH :=
  C.nativeRH_iff_primitiveGRH.trans
    (C.primitiveGRH_iff_textbookGRH.trans
      C.textbookGRH_iff_finiteFactorizationGRH)

/-- Ordinary RH is equivalent to cyclotomic Dedekind RH in the chain. -/
theorem nativeRH_iff_cyclotomicDedekindRH
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    _root_.RiemannHypothesis ↔ C.cyclotomicDedekindRH :=
  C.nativeRH_iff_finiteFactorizationGRH.trans
    C.finiteFactorizationGRH_iff_cyclotomicDedekindRH

/-- Ordinary RH is equivalent to abelian-over-Q Dedekind RH in the chain. -/
theorem nativeRH_iff_abelianQDedekindRH
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    _root_.RiemannHypothesis ↔ C.abelianQDedekindRH :=
  C.nativeRH_iff_cyclotomicDedekindRH.trans
    C.cyclotomicDedekindRH_iff_abelianQDedekindRH

/-- Ordinary RH is equivalent to the selected all-field Dedekind RH node. -/
theorem nativeRH_iff_allDedekindRH
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    _root_.RiemannHypothesis ↔ DEDEKIND_RH K :=
  C.nativeRH_iff_abelianQDedekindRH.trans
    C.abelianQDedekindRH_iff_allDedekindRH

/-- Compose the entire route from ordinary RH to GrandRH-plus. -/
theorem nativeRH_iff_grandRHPlus
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    _root_.RiemannHypothesis ↔ GRAND_RH_PLUS F :=
  C.nativeRH_iff_allDedekindRH.trans
    C.allDedekindRH_iff_grandRHPlus

/-- Expose every adjacent link and the total composite simultaneously. -/
theorem components
    (C : RHDirichletDedekindGrandFullEquivalenceChain A D K F) :
    (_root_.RiemannHypothesis ↔ D.closure.primitiveGRH) ∧
    (D.closure.primitiveGRH ↔ D.closure.textbookGRH) ∧
    (D.closure.textbookGRH ↔
      D.closure.finiteDirichletFactorizationGRH) ∧
    (D.closure.finiteDirichletFactorizationGRH ↔
      C.cyclotomicDedekindRH) ∧
    (C.cyclotomicDedekindRH ↔ C.abelianQDedekindRH) ∧
    (C.abelianQDedekindRH ↔ DEDEKIND_RH K) ∧
    (DEDEKIND_RH K ↔ GRAND_RH_PLUS F) ∧
    (_root_.RiemannHypothesis ↔ GRAND_RH_PLUS F) := by
  exact ⟨C.nativeRH_iff_primitiveGRH,
    C.primitiveGRH_iff_textbookGRH,
    C.textbookGRH_iff_finiteFactorizationGRH,
    C.finiteFactorizationGRH_iff_cyclotomicDedekindRH,
    C.cyclotomicDedekindRH_iff_abelianQDedekindRH,
    C.abelianQDedekindRH_iff_allDedekindRH,
    C.allDedekindRH_iff_grandRHPlus,
    C.nativeRH_iff_grandRHPlus⟩

end RHDirichletDedekindGrandFullEquivalenceChain

/--
A generalized Cayley lift, the three Dedekind bridges, and the existing
Dedekind/Grand chain assemble the complete route.
-/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hLift : D.frontier.generalizedCayleyLift) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F where
  cyclotomicDedekindRH := B.cyclotomicDedekindRH
  abelianQDedekindRH := B.abelianQDedekindRH
  nativeRH_iff_primitiveGRH :=
    D.frontier.nativeRH_iff_primitiveGRH hLift
  primitiveGRH_iff_textbookGRH :=
    D.closure.primitiveGRH_iff_textbookGRH
  textbookGRH_iff_finiteFactorizationGRH :=
    D.closure.textbookGRH_iff_finiteFactorizationGRH
  finiteFactorizationGRH_iff_cyclotomicDedekindRH :=
    B.finiteFactorization_iff_cyclotomicDedekindRH
  cyclotomicDedekindRH_iff_abelianQDedekindRH :=
    B.cyclotomicDedekindRH_iff_abelianQDedekindRH
  abelianQDedekindRH_iff_allDedekindRH :=
    B.abelianQDedekindRH_iff_allDedekindRH
  allDedekindRH_iff_grandRHPlus :=
    DedekindGrandRHFullEquivalenceChain.dedekindRH_iff_grandRHPlus C

/-- The GolPhi cross-Cayley presentation supplies the same full chain. -/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_GOLPHI_TRANSFER
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hCross : D.frontier.golPhiCrossCayleyTransfer) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN A D B C
    (D.frontier.generalizedCayleyLift_of_golPhiCrossTransfer hCross)

/-- The literal-zeta cross-Cayley presentation supplies the same full chain. -/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_ZETA_TRANSFER
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hCross : D.frontier.zetaCrossCayleyTransfer) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN A D B C
    (D.frontier.generalizedCayleyLift_of_zetaCrossTransfer hCross)

/-- First completed-L-factor nonvanishing supplies the same full chain. -/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_FIRST_FACTOR
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hFirst : D.frontier.firstCompletedLFactorNonzero) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN A D B C
    (D.frontier.generalizedCayleyLift_of_firstFactor hFirst)

/-- Four completed-L-factor nonvanishing supplies the same full chain. -/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_FOUR_FACTORS
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hFour : D.frontier.fourCompletedLFactorsNonzero) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN A D B C
    (D.frontier.generalizedCayleyLift_of_fourFactors hFour)

/-- The synchronized HVR/cyclotomic frontier supplies the same full chain. -/
theorem FULL_RH_DIRICHLET_DEDEKIND_GRAND_CHAIN_OF_HVR_PROPAGATION
    (A : ATierGrandRHStructural.IdentityPackage)
    (D : ATierableDirichletGRHIdentities.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (B : DirichletDedekindBridgePackage D.closure K)
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (hDecomp : D.hvr.divisorDecompositionAdapter)
    (hBase : D.hvr.rhBaseAdapter)
    (hPrimitive : D.hvr.primitivePacketToGRHAdapter)
    (hRelative : D.hvr.relativePropagationFromBase) :
    RHDirichletDedekindGrandFullEquivalenceChain A D K F :=
  FULL_RH_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE_CHAIN A D B C
    (D.hvr.relativePropagation_to_generalizedCayleyLift
      hDecomp hBase hPrimitive hRelative)

end LanglandsAssembly
