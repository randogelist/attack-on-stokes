# PRELEAN_AUDIT — FDSN_OZDI_EQUIVALENCE_CLOSURE

Status: PRELEAN_INTERFACE_PREPARED_UNCOMPILED.
Package: BKQRH_OZI.
Library: FDSN_OZDI_EQUIVALENCE_CLOSURE_PreLean.
Root: FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.main.
Admission module: FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.AdmissionCheck.
Toolchain: Lean 4.33.0.
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d.
Default targets unchanged.
Native request: not submitted.

## Source inventory

- PreLean/Condition.lean
  - FDSNEndpoint
  - NumericalEndpoint
  - CoefficientBaseAlgebraic
  - PolynomialRelationReflection
  - FDSN_OZDI_FAITHFUL_SPECIALIZATION
  - ConditionalEquivalenceTarget
  - SpecializationEquivalenceObligation
- PreLean/main.lean
- PreLean/AdmissionCheck.lean
- README.md
- FDSN_OZDI_EQUIVALENCE_CLOSURE_B-TIER.txt

## Correct logical condition

The FDSN endpoint is relative algebraic independence over
coefficientField in the generated germ fraction field. Numerical
OZDI is algebraic independence over ℚ of the specialized values.

The CX condition therefore separates:
1. CoefficientBaseAlgebraic: coefficientField is algebraic over ℚ.
2. PolynomialRelationReflection: every rational polynomial
   relation on the selected germ family is equivalent to the
   corresponding relation on the numerical odd-zeta tuple.

Do not require an injective field hom from the whole germ field
into ℂ. Point evaluation is not injective on germs, and an extension
field properly containing ℂ cannot generally embed back into ℂ
fixing constants.

The target equivalence is stated as a proposition and an explicit
unresolved obligation. No theorem proving the condition or the
equivalence is asserted in this revision.

## Source anchors inspected

- FDSN_ARITHMETICS/Spine/RelativeRank.lean:
  FDSN_ARITHMETICS gives AlgebraicIndependent coefficientField
  (jetInField).
- FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean:
  defines family, family_independent, jetGerm, jetValue, and
  the prime-row independence/germ transfer chain.
- FDSP2_HYPERTRANSCENDENCE/Spine/Field.lean:
  defines Generated, Ambient, coefficientField, jetInField,
  and fraction_independent.
- FDSN_OZDI_PRIME_LIFT/PrimeLift.lean:
  exact prime derivation to OZDI coefficient transport.
- FDSN_OZDI_PRIME_LIFT/Equivalence.lean:
  narrower relation-sensitive receiver equivalence under
  PrimeRowsIndependent.
- FDSN_OZDI_TRANSFER/PreLean/Spine/StructuralEquivalence.lean:
  numerical OZDI iff FunctionalAnnihilation, native work pass
  applies only to its recorded exact source revision.

## Static review status

The module structure and mathematical endpoint types have been
inspected. No Lean parser, elaborator, Lake build, kernel check,
or axiom audit was run. In particular:
- verify imports exist at the pinned Mathlib revision;
- verify IsAlgebraic and IntermediateField elaboration;
- verify aeval coercions in PolynomialRelationReflection;
- check the opt-in Lake root and module glob;
- check all declaration axioms after native compilation.

## Remaining WX

FS-01: exact index/family identification.
FS-02: coefficient-base algebraicity or an exact base-change theorem.
FS-03: polynomial relation reflection at specialization.
FS-04: derive the equivalence from FS-01–FS-03.

The three independent mathematical inputs FS-01–FS-03 remain WX.
FS-04 is a downstream proof obligation.

Remaining WX endpoints: 3


## Full chain interface added

ConditionalEquivalence.lean now imports the previously checked
OZDI structural receiver and defines:
- numericalOZDI_iff_PFA;
- FDSN_iff_PFA_under_condition;
- Conditional_FDSN_PFA_OZDI_Equivalence;
- FullConditionalEquivalenceObligation.

The full target is explicitly:

  CX_FDSN_OZDI_FAITHFUL_SPECIALIZATION
    -> (FDSNEndpoint ↔ FunctionalAnnihilation ↔ OZDI.Statement).

Only the right-hand numerical receiver equivalence is already
available from the earlier exact native work pass. The FDSNEndpoint
↔ FunctionalAnnihilation direction is not proved in this package.
It depends on FS-01/02/03 and remains open.

The specialization condition is polynomial relation reflection,
not injectivity of an impossible whole-germ-field embedding into ℂ.

ConditionalEquivalence.lean is newly added and uncompiled.
The package remains PRELEAN_INTERFACE_PREPARED_UNCOMPILED.
