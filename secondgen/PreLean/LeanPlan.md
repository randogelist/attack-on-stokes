# secondgen Lean implementation plan

## Package policy

- Keep the package opt-in; do not change repository default targets.
- Use the repository's pinned Lean 4.33.0 / Mathlib dependency only after
  checking the actual Lake configuration and imported package closure.
- Do not copy the full FDSP2 implementation into secondgen. Prefer a narrow
  adapter to its public declarations and exact source package.
- Keep all conjectural providers explicit in theorem arguments or named
  assumption structures.
- No `sorry`, `admit`, hidden axiom, or theorem-shaped placeholder.

## Candidate public interfaces

The following are design signatures, not yet Lean-checked declarations.

1. `GPMeasure`: the discrete measure on pairs ((n^{-2},\log n)), with
   explicit summability and moment theorems.
2. `gpMoment`: the moment identity
   `integral (t^k * x^m) d(mu_GP) = (-1)^m * zetaDeriv(m, 2*k+3)`.
3. `gpGram`: the finite sesquilinear Gram form and its positive
   semidefiniteness.
4. `FiniteRelationIdeal I`: the kernel of evaluation of multivariate
   rational polynomials at the selected coordinate family.
5. `PFunctional P`: the evaluated differential of a relation on a declared
   tangent vector.
6. `FDSPBoundaryAdapter`: an independently proved extension from the
   positive-parameter jet domain to the boundary value, if available.
7. `AHVRGramAdapter`: a map preserving the GP pairing, with the exact
   AHVRPNT hypotheses explicit.
8. `PAdmissionData`: the arithmetic relation object, functional jets,
   admissible deformations, and spectral representation, without asserting
   their compatibility.
9. `PCoherence`: the theorem proving the required commuting diagrams.
10. `UniversalPRealization`: forward realization and reconstruction maps.
11. `GlobalPClosure`: exact identification of the relation kernel.

## First source batch

Author only after static import inspection:

- `Spine/Foundations/GPMeasure.lean`
- `Spine/Foundations/ApéryAnchor.lean`
- `Spine/FDSP/BoundaryJet.lean`
- `Spine/Admission/RelationIdeal.lean`
- `Spine/Admission/PFunctional.lean`
- `Spine/Admission/Main.lean`

The first batch should establish definitions and elementary GP identities.
Do not include AHVRPNT, QQRH, KING/Royal Court, or global closure in the
initial compile target.

## Source now present

- `Spine/Arithmetic/GPFiniteGram.lean`
- `Spine/Arithmetic/AperyAnchor.lean`
- `Spine/Admission/PFunctional.lean`

The P-functional module follows the repository's existing
`MvPolynomial.aeval` / `MvPolynomial.pderiv` pattern. It defines the relation
ideal as the kernel of evaluation and the finite tangent functional. It does
not prove that the relation ideal is zero or that the functional separates
tangent directions.

## Next derivation batch

1. Prove the finite Gram matrix expansion and relate it to the sum-of-squares
   feature-map quadratic.
2. Define the FDSP2 boundary adapter only after the parent coefficient
   indexing and the zero-parameter domain are explicitly reconciled.
3. Add a finite-coordinate P-admission data structure; do not claim universal
   coverage merely from defining an evaluation map.

## Package scaffold

A separate package now exists at secondgen/lakefile.toml with Lean 4.33.0
pinned in secondgen/lean-toolchain. It requires the existing
IrrationalityOperator package and registers the three initial source modules
under the opt-in library target SecondgenPreLean. This is configuration
preparation only; dependency resolution and compilation have not been tested.

## FDSP2 boundary correction

The parent Mixed.lean theorem mixed_eval accepts arbitrary complex t, while
the public Jet label restricts t to positive reals. Together with
weight_iteratedDeriv_zero, the former supports the exact coefficient
evaluation at t=0. The remaining issue is not analytic evaluation but transfer
of functional algebraic independence to the numerical boundary specialization.
See FDSP2_BOUNDARY_JET_DERIVATION.md.

The FDSP boundary adapter source is now present at
`Spine/FDSP/BoundaryJetCoefficients.lean`. It reuses the parent
`mixed_eval` and `weight_iteratedDeriv_zero` declarations to isolate the
boundary Dirichlet coefficients. The final identification with zeta
derivatives and the transfer of algebraic independence to the boundary
specialization remain separate obligations.

## Master-register source adapters

The uploaded 48-axiom master register is mapped in
`MASTER_TXT_PRELEAN_AUDIT.md`. The first direct source adapter,
`Spine/FDSP/SourceAdapter.lean`, imports the existing parent
`FDSP2_HYPERTRANSCENDENCE.main` theorem source and re-exports the functional
hypertranscendence and continuum-dilation declarations. It deliberately does
not assert numerical odd-zeta independence.

The Apéry zeta(3) source is maintained in a separate Lean 4.18 package; do not
mix it into the Lean 4.33 secondgen package without a separately verified
port or a cross-toolchain-neutral arithmetic bridge.

## New on-paper closure candidates

- `GP_STRICT_GRAM_DERIVATION.md`: strict feature-sequence independence,
  strict limiting Gram positivity, and eventual full rank of finite
  truncations.
- `GP_MOMENT_DETERMINACY.md`: factorial moment bound, Carleman
  determinacy of all t-weighted x-marginals, and Hausdorff recovery of the
  conditional t-fibres. This yields uniqueness of the full two-variable
  GP measure from its mixed moments.

Both are complete on-paper candidates; their Lean formalizations remain
unwritten/unverified.

The Mathlib interface for the final GP-to-zeta identification has now been
source-inspected. The intended route uses
`zeta_eq_tsum_one_div_nat_cpow`, `LSeries_iteratedDeriv`,
`LSeries.logMul`, and `LSeries_smul`. The detailed adapter plan is
`GP_ZETA_LSERIES_BRIDGE.md`. This is a formalization plan, not an
elaborated theorem.

## P-functional mathematical identity

`P_ADMISSION_DIRECTIONAL_DERIVATIVE.md` records the exact finite-dimensional
chain-rule identity
`PFunctional(P,h) = d/dε P(Z+εh)|_{ε=0}`. The Lean interface now includes
`SupportedOn I` and `FiniteRelation I P`, so the finite sum is tied to the
actual polynomial coordinate support. The remaining source theorem should
formalize this chain rule without adding any independence assumption.

## P-admission Riesz node

The finite P-functional has a unique GP-Gram Riesz representative whenever
the relevant finite Gram block is strictly positive definite. The on-paper
derivation is in `P_ADMISSION_GP_RIESZ_REPRESENTATION.md`. The Lean
`PAdmissionNode` now carries a complex Riesz coefficient vector and an
explicit `gramRepresentation` equality field. This is intentionally a
proof obligation on node construction; the source does not claim every
polynomial relation automatically has an FDSP/AHVR realization.

## AHVRPNT interface correction

The exact AHVRPNT sources recover a Dirichlet-character zero-counting measure
from von-Mangoldt prime-power moments and a Poisson-kernel weak limit. This
is not the GP measure. See `AHVRPNT_INTERFACE_AUDIT.md`. The next bridge
must be a proved transform between the GP monomial feature space and the
AHVRPNT compactly-supported test-function space, or else keep the two
representations separate until such a transform exists.


## BX-10 formalization plan — FDSP2 boundary product Jacobian

The on-paper endpoint is in `FDSP_BOUNDARY_PRODUCT_JACOBIAN.md`. The
formalization should be split into small modules:

1. `BoundaryCoordinate.lean`: define
   (G_{k,m}(t)=(k!a_k)^{-1}
   \partial_s^m\partial_t^kF(3,t)) using the parent transform.
2. `BoundaryValue.lean`: prove (G_{k,m}(0)=\zeta^{(m)}(2k+3))
   from `mixed_eval` and `weight_iteratedDeriv_zero`.
3. `BoundaryDerivative.lean`: prove
   (G'_{k,m}(0)=(k+1)(a_{k+1}/a_k)\zeta^{(m)}(2k+5))
   using the parent mixed derivative identity at order (k+1).
4. `ZetaDerivativeNonzero.lean`: establish strict sign of
   `iteratedDeriv m riemannZeta s` for real (s>1) from the differentiated
   Dirichlet series.
5. `ProductJacobian.lean`: define the finite product map on (I), prove
   its derivative matrix is diagonal, and prove its determinant nonzero.
6. `PFunctionalDetection.lean`: combine with the minimal-relation gradient
   theorem and construct a coordinate tangent with nonzero P-response.

Keep the theorem scope at the analytic boundary. Do not import the
positive-(t) hypertranscendence theorem as if it directly asserted
numerical boundary algebraic independence. No module in this plan has been
compiled.

## Frozen foundational A-Tier identity batch — pre-Lean source layer

The ten A-TIER-DESIRED base identities now have a separate opt-in source layer under PreLean/Foundations/:

- A1EulerHomogeneous.lean
- A2BellJets.lean
- A3FiniteGramRiesz.lean
- A4DirichletSeriesJets.lean
- A5ExponentialLogSeparation.lean
- A6AtomicStieltjes.lean
- A7HausdorffMoments.lean
- A8HeatResolvent.lean
- A9ResolventTraceJets.lean
- A10FredholmVariation.lean

The new Lake library is FoundationalIdentities. It is opt-in and does not alter defaultTargets = [SecondgenPreLean].

Pre-Lean distinctions:
- A1 is a direct adapter to the pinned Mathlib EulerIdentity theorem.
- A2 records the complete Bell recurrence as a total sequence contract; the analytic derivative-composition theorem remains to be proved.
- A3 records generic finite weighted Gram and Riesz coordinate data; the sum-of-squares matrix identity and strict positivity proof remain.
- A4 records the log coefficient and summability interface. GP_ZETA_LSERIES_BRIDGE.md is source-inspected but not compiled.
- A5 records the finite exponential-polynomial row and separation hypotheses; asymptotic leading-term descent remains.
- A6 and A8 contain finite atomic transform kernels; countable-measure convergence and Fubini extensions remain.
- A7 records the finite complex-measure moment uniqueness boundary; the exact complex Riesz uniqueness API remains to be selected.
- A9 separates the general operator resolvent theorem from its trace-class spectral specialization.
- A10 is a contract boundary only until a trace-class Fredholm determinant API is source-identified. The finite-dimensional Jacobi layer is the safe first formalization target.

All modules are source-prepared, not compiled. No Lean/Lake/kernel execution or CI submission has been performed. No AX promotion is claimed. See FOUNDATIONAL_A_TIER_IDENTITIES_PRELEAN.md for the detailed register.