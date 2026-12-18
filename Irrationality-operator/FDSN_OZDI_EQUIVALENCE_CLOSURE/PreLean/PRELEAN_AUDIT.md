# PRELEAN_AUDIT — FDSN_OZDI_EQUIVALENCE_CLOSURE

Status: PRELEAN_STRENGTHENED_UNCOMPILED.
Package: BKQRH_OZI.
Library: FDSN_OZDI_EQUIVALENCE_CLOSURE_PreLean.
Root: FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.main.
Worker intended: leaner-e-01.
Toolchain: Lean 4.33.0.
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d.
Default targets unchanged.
Native request for this exact revision: not submitted.

## 1. FDSP2 capability assessment

FDSP2 does supply faithful arithmetic-function-to-right-half-plane-
germ realization. In Realization.lean:
- series_zero_iff proves injectivity on convergent arithmetic rows;
- series_aeval proves compatibility with multivariate polynomial
  evaluation;
- series_independent transfers arithmetic-row independence to
  right-half-plane germs.

This is a genuine existing theorem chain.

FDSP2 does NOT supply faithful specialization of those germs at
s=0. RightGerm is a germ at Re(s)→+∞, and point evaluation is a
different map.

## 2. Correct FDSN germ slice

The actual countable slice is
  (k,m) ↦ Jet(h=2k+3, t=t₀>0, m=m, l=0).

PreLean/FDSNInstance.lean now uses RightGerm explicitly and
restricts FDSN_ARITHMETICS_GERMS to this slice. It separately
retains the fraction-field RelativeRank family as a distinct
endpoint. Do not conflate RightGerm with Ambient.

The positive-t coefficient is
  (-log n)^m A(t₀/n²)n^(-(2k+3)).
It is a deformed zeta row.

## 3. Exact t=0 boundary improvement

PreLean/FDSP2BoundaryJet.lean introduces BoundaryJet, which allows
the parameter t=0, outside the existing positive-t Jet structure.

Fix h=3, logarithmic derivative order m, and inner t-derivative
order l=k. Then:
  A^(k)(0)=k! coeff(b,c,k),
and the boundary coefficient is exactly
  k! coeff(b,c,k) * (-log n)^m / n^(2k+3).

The diagonal scalar is nonzero by positivity of the FDSP2
coefficients. This is an exact coefficient-level match with the
ordinary odd-zeta derivative Dirichlet row and removes the
positive-t A(t/n²) deformation.

The existing positive-t prime-row/germ theorem does not cover
BoundaryJet. The boundary prime-row/germ independence must be
proved separately or by the generic FDSN prime criterion plus
prime-row linear independence.

## 4. The decisive point-specialization obstruction

The germ-to-point direction (analytic identity on a common
connected half-plane implies equality at s=0) should follow from
the existing mixed convergence estimates and the identity theorem.

The reverse direction, numerical relation -> germ relation, is
not supplied by FDSP2.

More strongly, Condition.lean now proves:
  germ algebraic independence
    -> (NoExceptionalSpecialization ↔ numerical OZDI).

Thus, after FDSP2's germ independence is available,
NoExceptionalSpecialization is logically equivalent to the target
numerical algebraic independence. It is not a weaker independent
CX assumption. Do not claim FDSP2 proves it.

## 5. Conditional chain

The honest target remains:
  CONDITION_NUMERICAL
    -> (RationalGermEndpoint ↔ PFA ↔ OZDI).

The PFA ↔ OZDI receiver is the separately native-work-passed
structural theorem. The germ-to-point relation reflection is not
provided by FDSP2; its difficult direction is equivalent to OZDI.

## 6. Source inventory

- PreLean/Condition.lean
- PreLean/ConditionalEquivalence.lean
- PreLean/FDSNInstance.lean
- PreLean/FDSP2Deformation.lean
- PreLean/FDSP2BoundaryJet.lean
- PreLean/FDSP2FaithfulGerm.lean
- PreLean/main.lean
- PreLean/AdmissionCheck.lean

Lake registration is opt-in. Default targets are unchanged.

## 7. Native risks

No parser, elaborator, Lake build, kernel check, or axiom audit
has been run on this strengthened revision.

Native diagnostics must check:
1. scoped Algebra ℚ RightGerm instance activation;
2. restriction of FDSN_ARITHMETICS_GERMS to the odd-jet slice;
3. the boundary coefficient identity and complex-power simplification;
4. nonzero diagonal scalar;
5. exact receiver theorem imports;
6. axiom reports for all new declarations.

## 8. Active WX inventory

FS-01: boundary-jet prime-row/germ independence.
FS-02: formal analytic relation descent on the common holomorphic
       half-plane.
FS-03: no-exceptional point specialization. Under germ independence
       this is equivalent to numerical OZDI itself.

Remaining WX endpoints: 3
