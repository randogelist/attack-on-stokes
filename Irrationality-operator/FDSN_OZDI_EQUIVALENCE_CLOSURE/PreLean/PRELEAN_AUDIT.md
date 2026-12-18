# PRELEAN_AUDIT — FDSN_OZDI_EQUIVALENCE_CLOSURE

Status: PRELEAN_STRENGTHENED_UNCOMPILED.
Package: BKQRH_OZI.
Library: FDSN_OZDI_EQUIVALENCE_CLOSURE_PreLean.
Root: FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.main.
Worker intended: leaner-e-01.
Toolchain: Lean 4.33.0.
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d.
Default targets unchanged.
Previous native request a1 failed at source commit 0092125caf6cdf1ca2547ef60a2fe9507c773676. Its diagnostics were retrieved from CI run 50211697245/job 154857695620. This revision includes repairs for those diagnostics; fresh native request required.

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


## 9. CI repair record — request a1

Observed failures:
1. FDSP2 Spine.Decay, Characters, Ordinary failed because the
   opt-in library omitted their source dependencies:
   Frontdoor.VariableTailEdge and
   FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled, with their
   Frontdoor dependency chain.
2. FDSP2FaithfulGerm.lean had an invalid zero-series proof and
   incorrect LSeries subtraction rewrite.
3. Condition.lean used unqualified MvPolynomial.aeval, and its
   section-variable parameterization was inconsistent.

Repairs published:
- registered Frontdoor.Definitions, DenominatorEdge, CubicGrowthEdge,
  AlphabetEdge, PrefixEdge, GeometricGrowthEdge, WeightAdmissionEdge,
  VariableTailEdge, and FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
  in the opt-in Lake library;
- rewrote the polynomial relation proof using series_zero_iff and
  series_aeval;
- rewrote arithmetic-function subtraction injectivity using
  germ_eq_iff and the pointwise LSeries_sub lemma;
- fully qualified MvPolynomial.aeval and made condition parameters
  explicit;
- refreshed AdmissionCheck to match the currently exported names.

The prior request a1 is immutable and remains failed. The current
source revision must be submitted as a new request and its diagnostics
checked independently.


## 10. CI repair record — request a2

Request a2 ran on native worker 01 and exposed the next source errors.

Repairs published:
- FDSP2FaithfulGerm.lean: fixed eventual-filter destructuring in the
  subtraction proof; the equality and two convergence hypotheses
  are now destructured separately.
- Condition.lean: replaced fragile algebraicIndependent_iff
  tactic sequencing with AlgebraicIndependent.eq_zero_of_aeval_eq_zero;
  corrected the equivalence directions and rewrote the family
  reindexing by explicit function equality.
- FDSP2BoundaryJet.lean: rewrote the boundary coefficient denominator
  as n^(2*l+3), avoiding a natural-number negative exponent; opened
  the scoped RightGerm algebra instance.
- FDSP2Deformation.lean: normalized the coefficient identity,
  made the natural-number binders explicit, and opened the scoped
  RightGerm algebra instance.
- AdmissionCheck.lean: synchronized checks to actual declarations.

Dependency registration succeeded in a2: Frontdoor and
FRONTDOOR_SPECIALISATION_2 dependencies compiled, as did
FDSP2 Spine.Decay, Characters, Ordinary, Mixed, Weight, and the
FDSN RelativeRank source.

Fresh request a3:
- request ID: fdsn-ozdi-equiv-prelean-e01-20261218-a3
- worker: leaner-e-01
- source commit: 6dcbef7016bd91ab51c2532f4afff6997bd2b287
- scheduler commit: 5c7131ddaf04b41abbfc0b11b825255d7ac990f8
- target: +FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.AdmissionCheck:leanArts

Request a3 has been published. Its native compiler result has not
yet been observed. No local Lean execution was performed.


## 11. CI repair record — request a3

Request a3 reached the native build phase and exposed:
- FDSP2FaithfulGerm now compiled successfully.
- Condition.lean: polynomial relation proof binders and family
  reindexing needed explicit correction.
- FDSP2BoundaryJet: RightGerm relation polynomial needed the
  existing complex scalar algebra; coefficient formula was
  normalized to inverse powers.
- FDSP2Deformation: positive-neighborhood notation was unsupported
  in this context; replaced by nhdsWithin (0) (Set.Ioi 0), and
  coefficient powers normalized to inverse powers.
- FDSNInstance: rational algebra on RightGerm needs composition of
  the existing scoped ℂ-algebra with algebraMap ℚ ℂ.

Repairs published:
- Condition.lean uses named polynomial binders and explicit
  reindexing simplification.
- FDSP2BoundaryJet and FDSP2Deformation use ℂ-coefficient
  polynomial relation interfaces, matching the scoped
  Algebra ℂ RightGerm.
- Boundary coefficients use multiplication by inverse powers,
  avoiding division normalization failures.
- FDSNInstance installs the rational scalar algebra via
  Algebra.compHom RightGerm (algebraMap ℚ ℂ).

Fresh request a4:
- request ID: fdsn-ozdi-equiv-prelean-e01-20261218-a4
- worker: leaner-e-01
- source commit: 0e45e5af3730e6340b51ec008c31964a32df144d
- scheduler commit: 42f078b7a286270e68219525af480ce04237b4dc
- target: +FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.AdmissionCheck:leanArts

Request a4 is published. Workflow execution result was not yet
visible when this audit update was written.


## 12. CI repair record — request a4

Request a4 compiled FDSP2BoundaryJet successfully and FDSP2FaithfulGerm
successfully. It exposed only:
- FDSP2Deformation: unavailable `𝓝` notation in this import context;
- Condition: wrong argument order when applying polynomial-relation
  reflection to AlgebraicIndependent.eq_zero_of_aeval_eq_zero.

Repairs:
- replaced `𝓝` with the topology constant `nhds` in the boundary-limit target;
- used `algebraicIndependent_iff.mp` directly, applying the polynomial
  and relation proof in the correct order.

BoundaryJet itself compiled in a4; only an unused-variable warning
was emitted.

Fresh request a5:
- request ID: fdsn-ozdi-equiv-prelean-e01-20261218-a5
- worker: leaner-e-01
- source commit: abf4284638b617e79d48827db263b70886943cdf
- scheduler commit: 21c1baef4f5f4e53a80f9ec1d528680d53008d53
- target: +FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.AdmissionCheck:leanArts

Request a5 is published. Its native result is not yet observed.
