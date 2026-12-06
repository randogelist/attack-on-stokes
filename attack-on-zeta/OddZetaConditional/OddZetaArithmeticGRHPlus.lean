import OddZetaConditional.RHToOddZetaFiniteArithmetic
import LanglandsAssembly.SoftATierExactPLSIMasterClosure

/-!
# Arithmetic RH-plus targets for uniform odd-zeta irrationality

Ordinary RH, Dirichlet GRH, and Grand RH are zero-location statements.  The
canonical odd-zeta problem additionally needs a finite arithmetic transfer:
subexponential control of a literal prime-Laguerre statistic must produce the
integer cross-checks for the fixed Euler-Hankel roots.

This module names that strengthened target without declaring an inhabitant.
It has two levels.

* `ODD_ZETA_ARITHMETIC_RH_PLUS` is the minimal Riemann-zeta version.  It
  consists of literal RH, the explicit Riemann prime-Laguerre analytic
  providers, and the already named finite extraction conjecture.
* `ArithmeticGrandRHPlus A F` is the project-family version.  It consists of
  `GRAND_RH_PLUS F` and a transfer from the actual finite arithmetic bound for
  `A` to `CONJECTURE_ZETA_ODD`.

For the selected exact master package, the second target is equivalent to the
same extraction transfer conjoined with global PLSI conservation, AHVRPNT
resolvent exhaustion, or the finite prime-Laguerre bound.  Hence it is a
single interconnection point for the existing project atlas.

No new axiom, RH inhabitant, extraction inhabitant, or irrationality premise is
declared.  PREPARED_SOURCE: static source only; native verification is
separate.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.OddZetaArithmeticGRHPlus

open RHToOddZetaFiniteArithmetic
open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.SoftATierExactPLSIMasterClosure

/-- The minimal Riemann-zeta target.  The analytic provider package contains
only the literal formula, summability, tail, and zero-free Taylor-control
obligations.  The last conjunct is the finite arithmetic extraction target. -/
def ODD_ZETA_ARITHMETIC_RH_PLUS : Prop :=
  _root_.RiemannHypothesis ∧
    RiemannPrimeLaguerreProviders ∧
      CONJECTURE_RH_ODD_ZETA_EXTRACTION

/-- The minimal target gives the actual uniform odd-zeta irrationality goal. -/
theorem ODD_ZETA_ARITHMETIC_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (h : ODD_ZETA_ARITHMETIC_RH_PLUS) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_EXTRACTION_CONJECTURE
    h.2.1 h.2.2 h.1

/-- Arithmetic extraction from one project's literal finite prime-Laguerre
bound into the fixed canonical Euler-Hankel admission. -/
def FiniteArithmeticExtraction (A : AutomorphicData) : Prop :=
  FiniteArithmeticBound A → CONJECTURE_ZETA_ODD

/-- Generalized project target: Grand RH plus the missing arithmetic-content
transfer.  The family and arithmetic datum are explicit parameters. -/
def ArithmeticGrandRHPlus
    (A : AutomorphicData) (F : LanglandsFamily) : Prop :=
  GRAND_RH_PLUS F ∧ FiniteArithmeticExtraction A

/-- Under the actual arithmetic/family alignment and the finite-arithmetic
RH equivalence, the generalized target supplies canonical admission. -/
theorem arithmeticGrandRHPlus_to_conjectureZetaOdd
    (A : AutomorphicData) (F : LanglandsFamily)
    (alignment : ArithmeticPLSIAlignment A F)
    (equivalence : EquivalenceConditions A)
    (h : ArithmeticGrandRHPlus A F) :
    CONJECTURE_ZETA_ODD := by
  have hArithmetic : GRAND_RH A :=
    (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH A F alignment).1 h.1
  have hFinite : FiniteArithmeticBound A :=
    (GRAND_RH_iff_finiteArithmeticBound A equivalence).1 hArithmetic
  exact h.2 hFinite

/-- The generalized target therefore gives irrationality of every actual odd
zeta value. -/
theorem arithmeticGrandRHPlus_to_allOddZetaIrrational
    (A : AutomorphicData) (F : LanglandsFamily)
    (alignment : ArithmeticPLSIAlignment A F)
    (equivalence : EquivalenceConditions A)
    (h : ArithmeticGrandRHPlus A F) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (arithmeticGrandRHPlus_to_conjectureZetaOdd
      A F alignment equivalence h)

/-- With the actual equivalence conditions, the target can be read entirely
at the finite prime-Laguerre level. -/
theorem arithmeticGrandRHPlus_iff_finiteArithmetic
    (A : AutomorphicData) (F : LanglandsFamily)
    (alignment : ArithmeticPLSIAlignment A F)
    (equivalence : EquivalenceConditions A) :
    ArithmeticGrandRHPlus A F ↔
      FiniteArithmeticBound A ∧ FiniteArithmeticExtraction A := by
  constructor
  · intro h
    have hArithmetic : GRAND_RH A :=
      (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH A F alignment).1 h.1
    exact ⟨(GRAND_RH_iff_finiteArithmeticBound A equivalence).1 hArithmetic,
      h.2⟩
  · rintro ⟨hFinite, hExtract⟩
    have hArithmetic : GRAND_RH A :=
      (GRAND_RH_iff_finiteArithmeticBound A equivalence).2 hFinite
    exact ⟨(GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH A F alignment).2 hArithmetic,
      hExtract⟩

/-- The exact selected family and arithmetic datum already registered in the
project master package. -/
abbrev selectedFamily : LanglandsFamily :=
  SoftATierExactPLSIMasterClosure.langlandsFamily

abbrev selectedMaster : ExactMasterBridgePackage :=
  SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

abbrev selectedArithmetic : AutomorphicData :=
  selectedMaster.arithmeticData

/-- Main project target.  This is the suggested generalized-RH anchor. -/
def ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS : Prop :=
  ArithmeticGrandRHPlus selectedArithmetic selectedFamily

/-- Selected project target to the actual odd-zeta goal. -/
theorem ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (h : ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  arithmeticGrandRHPlus_to_allOddZetaIrrational
    selectedArithmetic selectedFamily
    selectedMaster.arithmeticAlignment
    selectedMaster.arithmeticEquivalence h

/-- Selected target expressed as finite prime-Laguerre control plus the one
content-extraction transfer. -/
theorem ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_FINITE_ARITHMETIC :
    ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS ↔
      FiniteArithmeticBound selectedArithmetic ∧
        FiniteArithmeticExtraction selectedArithmetic :=
  arithmeticGrandRHPlus_iff_finiteArithmetic
    selectedArithmetic selectedFamily
    selectedMaster.arithmeticAlignment
    selectedMaster.arithmeticEquivalence

/-- The same target expressed at the global PLSI node. -/
theorem ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_GLOBAL_PLSI :
    ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS ↔
      GlobalConservation selectedMaster.globalAdapter ∧
        FiniteArithmeticExtraction selectedArithmetic := by
  exact and_congr
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      selectedFamily selectedMaster.globalAdapter).symm
    Iff.rfl

/-- The same target expressed at the AHVRPNT universal-resolvent node. -/
theorem ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS_IFF_AHVRPNT_EXHAUSTION :
    ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS ↔
      AHVRPNTUniversalResolventExhaustion selectedMaster.weightedReadout ∧
        FiniteArithmeticExtraction selectedArithmetic := by
  have hExhaustionGrand :
      AHVRPNTUniversalResolventExhaustion selectedMaster.weightedReadout ↔
        GRAND_RH_PLUS selectedFamily :=
    (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI selectedMaster.weightedReadout).trans
      (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
        selectedFamily selectedMaster.globalAdapter)
  exact and_congr hExhaustionGrand.symm Iff.rfl

end AttackOnZeta.OddZetaArithmeticGRHPlus
