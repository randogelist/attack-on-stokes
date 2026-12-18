# FDSN_OZDI_EQUIVALENCE_CLOSURE — PreLean

Target: conditional equivalence between the exact FDSN relative
independence specialization, P-functional annihilation, and numerical
OZDI.

## Intended theorem

  CX_FDSN_OZDI_FAITHFUL_SPECIALIZATION
    -> (FDSN_ARITHMETICS_OZDI ↔ PFA ↔ OZDI).

The actual FDSN theorem is relative algebraic independence of the
FDSP2 jet family over coefficientField in the fraction field of the
generated germ algebra. It is not numerical OZDI.

## Correct specialization condition

Do not posit an injective field hom from the whole germ fraction
field to ℂ. A germ field properly extending ℂ cannot generally embed
back into ℂ over ℂ, and point evaluation is not injective on germs.

Instead the CX condition has two parts:

1. CoefficientBaseAlgebraic: the FDSN coefficient field is algebraic
   over ℚ, so relative algebraic independence can be compared with
   independence over ℚ.
2. PolynomialRelationReflection: for every rational polynomial P,
   P vanishes on the selected FDSN germ family iff it vanishes on
   the intended numerical odd-zeta tuple.

The second condition is the substantive analytic specialization
rigidity input. It is not proved in this package.

## Files

- PreLean/Condition.lean — formal definitions of the FDSN endpoint,
  numerical endpoint, coefficient-base condition, relation-reflection
  condition, and conditional-equivalence target.
- PreLean/main.lean — opt-in root.
- PreLean/AdmissionCheck.lean — declaration checks.
- PreLean/PRELEAN_AUDIT.md — static and evidence audit.
- FDSN_OZDI_EQUIVALENCE_CLOSURE_B-TIER.txt — derivation and endpoint map.

## Current evidence

PreLean interface only. No incomplete proof placeholders and no
hidden theorem claim. The conditional-equivalence theorem is an
explicit remaining obligation. The previously compiled
OZDI ↔ FunctionalAnnihilation theorem is a separate result and does
not discharge the FDSN specialization condition.


## Full chain interface

ConditionalEquivalence.lean now imports the existing OZDI receiver
work-pass module and defines the exact requested target:

  FDSNEndpoint ↔ FunctionalAnnihilation ↔ OZDI.Statement

under FDSN_OZDI_FAITHFUL_SPECIALIZATION.

The right equivalence OZDI ↔ FunctionalAnnihilation is imported
from the previously checked target. The left equivalence
FDSNEndpoint ↔ FunctionalAnnihilation remains an explicit
SpecializationEquivalenceObligation; it is not claimed proved.


## Exact FDSN source instantiation

PreLean/FDSNInstance.lean now imports the actual FDSN relative
endpoint and constructs a countable slice of the full FDSP2 Jet
family by fixing h and t and varying the two natural derivative
labels. The full Jet type itself is uncountable and is not
incorrectly identified with the countable OZDI index.

The existing FDSN theorem restricts to this slice using
AlgebraicIndependent.comp and the proved injectivity of the slice.

The remaining condition compares the selected germ slice with the
canonical OZDI numerical jet through polynomial-relation reflection
and exact relative base-change.

Important correction: the full FDSN coefficientField contains the
argument germ, which is transcendental. Therefore "coefficientField
is algebraic over ℚ" is not a viable assumption for the actual full
endpoint. The package uses the explicit RelativeBaseChange property
instead.

Current mathematical WX: relative base-change and polynomial
relation reflection. The countable slice/index map is constructed.
