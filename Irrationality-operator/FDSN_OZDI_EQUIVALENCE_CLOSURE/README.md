# FDSN_OZDI_EQUIVALENCE_CLOSURE — strengthened PreLean

Target:

  CONDITION -> (FDSN_OZDI_GERM ↔ PFA ↔ OZDI).

Here FDSN_OZDI_GERM is rational algebraic independence of the
actual selected FDSP2 analytic germs. It is not the full
relative-rank theorem over coefficientField; the latter is a
stronger, different endpoint.

## What FDSP2 already supplies

FDSP2 provides two substantial pieces:

1. FDSN_ARITHMETICS_GERMS: algebraic independence over ℂ of
   the complete right-half-plane germ family. The new
   FDSNInstance.lean restricts this theorem to the countable
   odd-shift slice h=2k+3, m=derivative order, l=0, and then
   restricts scalars to ℚ.
2. series_polynomial_relation_iff: the Dirichlet-series
   realization is faithful between convergent arithmetic functions
   and their right-half-plane germs. It proves equality of
   polynomial-relation ideals at the arithmetic-function and
   germ levels.

Thus FDSP2 already gives faithful arithmetic-function-to-germ
realization. This is not yet faithful point specialization.

## Exact deformation

For the selected untwisted row, the coefficient is

  (-log n)^m * A(t/n^2) * n^(-(2k+3)).

The ordinary zeta-derivative coefficient is

  (-log n)^m * n^(-(2k+3)).

The additional factor A(t/n^2) remains for every admissible t>0.
The new FDSP2Deformation.lean records this exact identity and the
coefficient-level t→0 boundary-limit obligation.

A pointwise coefficient limit as t→0 does not by itself preserve
algebraic independence. Nor does algebraic independence of germs
at infinity imply algebraic independence of their values at s=0.

## Exact remaining specialization

The two directions are separated:

- AnalyticRelationDescent: a relation of the continued germs
  descends to the selected finite point. This should follow from
  holomorphic continuation on the common half-plane and the
  identity theorem.
- NoExceptionalSpecialization: a rational polynomial relation at
  the finite point already holds as a relation of the germs.
  This is the substantive missing faithfulness condition.

Together they give polynomial-relation reflection and hence

  FDSN_OZDI_GERM ↔ numerical OZDI.

The already native-work-passed receiver then gives

  CONDITION -> (FDSN_OZDI_GERM ↔ PFA ↔ OZDI).

## Files

- PreLean/Condition.lean — exact relation-descent and
  no-exceptional-specialization contract.
- PreLean/FDSNInstance.lean — actual FDSP2 odd-shift slice and
  germ independence.
- PreLean/FDSP2FaithfulGerm.lean — arithmetic-function/germ
  relation equivalence already supplied by FDSP2.
- PreLean/FDSP2Deformation.lean — exact A(t/n²) deformation
  coefficient and boundary-limit obligation.
- PreLean/ConditionalEquivalence.lean — conditional composition
  with PFA and OZDI.
- PreLean/AdmissionCheck.lean — declaration and axiom checks.
- PreLean/PRELEAN_AUDIT.md — static evidence and open obligations.
- FDSN_OZDI_EQUIVALENCE_CLOSURE_B-TIER.txt — detailed endpoint map.

## Assessment

FDSP2 supplies the arithmetic-to-germ faithful realization and
unconditional germ independence. It does NOT currently supply the
no-exceptional-point-specialization theorem. This is the remaining
mathematical gap; it is not discharged by prime-row independence.

Status: PRELEAN_STRENGTHENED_UNCOMPILED.
