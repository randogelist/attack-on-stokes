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


## Assessment: does FDSP2 supply the desired faithful specialization?

**Partially, and in an important exact sense.**

FDSP2 proves faithful arithmetic-to-germ realization:
- series_zero_iff: a convergent arithmetic function has zero
  right-half-plane L-series germ iff the arithmetic function is zero;
- series_aeval: polynomial evaluation commutes with the series map.

The new FDSP2FaithfulGerm.lean packages the consequence:
polynomial relations among convergent arithmetic rows are equivalent
to polynomial relations among their right-half-plane germs.

It does NOT prove that a polynomial relation at the finite point
s=0 lifts back to a germ relation. This is the no-exceptional-
specialization condition and remains the main numerical WX.

## Exact FDSN slice

The corrected countable slice is
(k,m) ↦ Jet(h=2k+3, t=t₀>0, m=m, l=0).

Its finite-point value is a weighted moment with coefficient
A(t₀/n²), not the ordinary odd-zeta derivative. The new
fdsnOddJet_value_eq_weighted_LSeries theorem records this exact
deformation. A(t)=weightFunction has constant coefficient 1 and
strictly positive higher coefficients, so it is nonconstant.

The resulting moment sequence is an infinite upper-shift
deformation of ζ^(m)(2k+3). Invertibility on a sequence space
does not by itself preserve finite polynomial relation ideals.

## Endpoint distinction

The actual FDSN theorem is relative algebraic independence over
coefficientField. It implies rational germ independence by
restrictScalars. The converse is not automatic.

Therefore the natural conditional biconditional is:

  CONDITION_NUMERICAL
    -> (RationalGermEndpoint ↔ PFA ↔ OZDI),

and the full FDSN theorem is a sufficient provider of
RationalGermEndpoint.

For a literal biconditional using the stronger full relative
FDSN endpoint, the additional CX RelativeBaseChange is required.
The package exposes FullRelativeEquivalenceCondition and the
corresponding conditional theorem explicitly; FDSP2 does not
supply this base-change equivalence automatically.


## Full relative-endpoint biconditional

The package now distinguishes the rational germ shadow from the
full relative FDSN_ARITHMETICS endpoint.

The aggregate condition is
FullFDSN_OZDI_EQUIVALENCE_CONDITION, consisting of:
1. RelativeBaseChange: full FDSN independence over coefficientField
   iff rational independence of the selected germ family;
2. FDSN_OZDI_FAITHFUL_SPECIALIZATION: polynomial relation reflection
   between the selected germs and the numerical OZDI tuple.

Under this combined condition, ConditionalEquivalence.lean exposes:

  fullRelativeFDSN_iff_PFA_OZDI_under_condition

with conclusion:

  (FDSN_ARITHMETICS_OZDI ↔ PFA) ∧ (PFA ↔ OZDI).

The first component is not supplied automatically by FDSP2; it is
an explicit CX/base-change input. The second includes the
no-exceptional-specialization input.


## Stronger conclusion: FDSP2 faithful specialization

FDSP2 does provide faithful arithmetic-function-to-right-half-plane-
germ realization through series_zero_iff and series_aeval. It also
provides algebraic independence of the full analytic-germ family.

It does not provide faithful evaluation of those germs at s=0.
Germ equality at infinity does not make point evaluation injective.
The reverse implication, numerical relation -> germ relation, is
equivalent to numerical OZDI once the germ family is independent.
Condition.lean now proves this logical equivalence explicitly.
Therefore this missing condition is not an independent weaker CX.

## Exact boundary improvement

A better coefficient match is available at the t=0 boundary:
fix h=3 and use the inner t-derivative order l=k. Then

  mixedCoeff(A,3,0,m,k,n)
    = k! * coeff(b,c,k) * (-log n)^m / n^(2k+3).

The scalar is nonzero. This gives the ordinary odd-zeta derivative
Dirichlet row exactly, without the positive-t A(t/n²) deformation.

The existing Jet requires t>0, so this boundary family still needs
its own prime-row/germ-independence proof. The new
PreLean/FDSP2BoundaryJet.lean records the exact coefficient identity
and the remaining boundary independence interface.

Even this improved boundary construction yields zeta-derivative
germ independence, not numerical OZDI by itself. The point-value
no-exceptional-specialization remains the true arithmetic gap.

Current assessment:
- arithmetic-function -> germ faithfulness: supplied by FDSP2;
- boundary coefficient matching: exact on paper, PreLean encoded;
- boundary prime-row/germ independence: open formal obligation;
- germ relation -> value relation: expected from identity theorem
  and mixed convergence bounds;
- value relation -> germ relation: equivalent to numerical OZDI,
  not supplied by FDSP2.
