# secondgen PreLean workspace

This directory contains static mathematical preparation and source candidates. It is not a Lean-verified package.

## First implemented source layer

- [GPFiniteGram.lean](Spine/Arithmetic/GPFiniteGram.lean): finite arithmetic features, truncated moments, finite Gram entries, and direct positive semidefiniteness of the associated finite feature-map quadratic form.
- [AperyAnchor.lean](Spine/Arithmetic/AperyAnchor.lean): exact integer Apéry numbers and rational cubic-harmonic companion, with elementary initial values.

## Immediate limitations

1. The finite Gram module does not yet prove the double-sum matrix identity between the quadratic feature-map expression and the entries gramFinite.
2. The infinite limit identifying the GP moments with zeta derivatives is not yet formalized.
3. Strict positive definiteness is not claimed.
4. The Apéry ratio limit is not reproved here; it remains a classical theorem to be imported with an exact statement or developed separately.
5. The FDSP2 positive-parameter jet theorem does not directly cover the zero-parameter boundary used by the simplest coefficient extraction.

## Next source work

1. Prove the finite matrix/quadratic-form expansion.
2. Establish summability and the infinite GP moment identities.
3. Audit the Apéry companion against the exact classical normalization.
4. Define the finite polynomial relation ideal and differential P-functional.
5. Only then add AHVRPNT and QQRH adapters.

- [PFunctional.lean](Spine/Admission/PFunctional.lean): finite-coordinate
  polynomial evaluation, its exact relation ideal, evaluated formal gradient,
  and a finite tangent P-functional. No separation theorem is asserted.

- [FDSP2_BOUNDARY_JET_DERIVATION.md](FDSP2_BOUNDARY_JET_DERIVATION.md):
  exact on-paper boundary coefficient identity from the parent arbitrary-t
  mixed-evaluation theorem; the numerical independence transfer remains open.

The separate secondgen Lake package is pinned to Lean 4.33.0 and requires the
existing IrrationalityOperator package. Its opt-in library target is
SecondgenPreLean. No build has been run.

- [BoundaryJetCoefficients.lean](Spine/FDSP/BoundaryJetCoefficients.lean):
  adapter to the parent arbitrary-parameter mixed-evaluation theorem,
  specializing the Dirichlet coefficient formula at t=0.

The FDSP coefficient adapter is
[BoundaryJetCoefficients.lean](Spine/FDSP/BoundaryJetCoefficients.lean).
It imports the parent mixed-jet source and specializes its coefficient
representation at the boundary parameter. Its source theorem is not a
numerical independence transfer.

- [MASTER_TXT_PRELEAN_AUDIT.md](MASTER_TXT_PRELEAN_AUDIT.md): source-bound
  classification of all 48 declarations in the uploaded master register,
  with direct secondgen relevance, existing source packages, and evidence
  boundaries.

- [SourceAdapter.lean](Spine/FDSP/SourceAdapter.lean): narrow re-export of
  the parent FDSP2 hypertranscendence and continuum-dilation theorem source;
  it does not redeclare either result as an axiom.

- [GP_STRICT_GRAM_DERIVATION.md](GP_STRICT_GRAM_DERIVATION.md): strict
  positive definiteness of every finite limiting GP Gram block and eventual
  full rank of finite truncations.
- [GP_MOMENT_DETERMINACY.md](GP_MOMENT_DETERMINACY.md): Carleman/Hausdorff
  proof that the full GP mixed-moment family uniquely determines its
  two-variable positive measure.

- [GP_ZETA_LSERIES_BRIDGE.md](GP_ZETA_LSERIES_BRIDGE.md): source-inspected
  route from Mathlib's LSeries derivative theorem to the GP zeta-derivative
  moments and the FDSP₂ boundary coefficient identity.

- [P_ADMISSION_DIRECTIONAL_DERIVATIVE.md](P_ADMISSION_DIRECTIONAL_DERIVATIVE.md):
  identifies the finite P-functional exactly with the directional derivative
  of polynomial evaluation along an admissible tangent.

The finite P-functional source now also includes additivity and homogeneity
in its tangent argument, plus an explicit `SupportedOn I` condition tying
the finite sum to the polynomial's coordinate support.

- [PAdmissionNode.lean](Spine/Admission/PAdmissionNode.lean): finite
  convergence node bundling one arithmetic polynomial relation, its
  finite-support differential P-functional, and a GP Gram energy on the
  same finite coordinate set. It proves only the exact relation evaluation
  and Gram nonnegativity; it does not assert an unproved bridge between them.

- [P_ADMISSION_GP_RIESZ_REPRESENTATION.md](P_ADMISSION_GP_RIESZ_REPRESENTATION.md):
  finite GP-Gram Riesz representation of the P-functional.
- [AHVRPNT_INTERFACE_AUDIT.md](AHVRPNT_INTERFACE_AUDIT.md): source-level
  correction distinguishing the GP arithmetic measure from AHVRPNT's
  prime-power/zero-counting Poisson measure.

- [P_ADMISSION_NODE_CONSTRUCTION.md](P_ADMISSION_NODE_CONSTRUCTION.md):
  separates the current PAdmissionNode's explicit proof-obligation fields
  from the future constructor theorem that computes the Riesz vector.

The first CI source pass has been statically tightened: GPFiniteGram now
contains only the finite weighted Gram/PSD/symmetry core; the FDSP2 boundary
adapter explicitly imports Mixed and Weight; and the PFunctional tangent
homogeneity proof is explicit. The earlier C1-C3 r2 requests bind an older
commit and do not test these repairs.

## CI package isolation correction

The package now separates the stable first-wave foundation
(`SecondgenPreLean`) from the dependent P-admission node
(`SecondgenAdmissionNode`) and FDSP2 adapters (`SecondgenFDSP`).
Only the stable foundation remains a default target. The missing
`Secondgen.GP.gramPairing` declaration referenced by PAdmissionNode has
also been restored in GPFiniteGram.

The admission integration defect is fixed: `gramPairing` is restored in
GPFiniteGram, and the Lake package isolates the stable C1-C3 foundation from
the opt-in PAdmissionNode and FDSP2 libraries. Fresh r4 first-wave requests
are bound to source commit `06b405e6f968c9e1525a224fe1fe94a90e39bb01`
on worker `leaner-e-01`.

- [P_MINIMAL_RELATION_GRADIENT.md](P_MINIMAL_RELATION_GRADIENT.md):
  proves that a nonzero minimal-degree arithmetic polynomial relation has
  a nonzero evaluated gradient, while keeping FDSP tangent separation as a
  separate transversality obligation.

- [FDSP_TANGENT_SEPARATION_CRITERION.md](FDSP_TANGENT_SEPARATION_CRITERION.md):
  reduces P-functional detection on FDSP deformations to a finite Jacobian
  rank condition or an explicit nonzero determinant minor.

- [FDSP_BOUNDARY_PRODUCT_JACOBIAN.md](FDSP_BOUNDARY_PRODUCT_JACOBIAN.md):
  constructs an independent-dilation product map whose finite Jacobian is
  diagonal with explicitly nonzero entries, giving full tangent rank at the
  arithmetic boundary coordinates.

The FDSP boundary product Jacobian now provides an explicit full-rank
tangent at the arithmetic boundary, recorded as BX-10. This closes the
abstract P-functional tangent-separation obligation on paper; it does not
close numerical independence or positive-t hypertranscendence transfer.

- [P_ADMISSION_FINITE_GRAM_CONSTRUCTOR.md](P_ADMISSION_FINITE_GRAM_CONSTRUCTOR.md):
  derives the finite Gram expansion and a constructive inverse-Gram
  admission theorem, replacing arbitrary Riesz witness fields by outputs.

- [P_RELATION_PERSISTENCE_OBSTRUCTION.md](P_RELATION_PERSISTENCE_OBSTRUCTION.md):
  records the exact counterexample showing why function-germ algebraic
  independence and a full-rank boundary Jacobian do not eliminate numerical
  boundary relations.

- [C4_ADMISSION_NODE_PRELEAN.md](C4_ADMISSION_NODE_PRELEAN.md):
  records the exact PAdmissionNode import closure, current witness-carrying
  semantics, constructive inverse-Gram refactor, and CI admission gate.

- [FDSP_OSCULATING_P_FUNCTIONAL.md](FDSP_OSCULATING_P_FUNCTIONAL.md):
  develops the higher-order shared-parameter P-functional, its analytic
  finite-contact/persistent-relation dichotomy, and the all-order boundary
  jet formula.

## Isolated FDSP osculating package

The parent-dependent FDSP work is separated into [secondgen-fdsp](../../secondgen-fdsp/README.md).
Its `SecondgenFdspBoundary` library compiles the existing parent boundary
coefficient adapter; `SecondgenFdspOsculating` adds the shared-parameter
composition and iterated-derivative response definitions. This avoids
reintroducing the parent FDSP dependency into the arithmetic P-ADMISSION
core. The osculating interface is definitions-only at this stage; the
all-order jet theorem and analytic finite-contact/persistence dichotomy
remain to be formalized.


- [P_ADMISSION_GP_HVR_COMPATIBILITY.md](../../Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_GP_HVR_COMPATIBILITY.md): finite q=0 HVR block-Hankel realization of the code-weighted P Gram, Loewner domination over the canonical GP Gram, and transport of the same P-functional between the two Riesz representatives. This is on-paper only; it does not identify the two measures or close relation persistence.
