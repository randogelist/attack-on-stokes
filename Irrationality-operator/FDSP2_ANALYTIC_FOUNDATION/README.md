# FDSP2_ANALYTIC_FOUNDATION

Status: extracted PRELEAN support library.
Purpose: reusable analytic specialization machinery for FDSP2-generated
holomorphic branch families.
Consumer: FDSP2_CLASSICAL_SCHANUEL_MATCH.
Role: supporting infrastructure only; it does not prove universal classical Schanuel.
Toolchain: Lean 4.33.0 (inherited from Irrationality-operator).

## Modules

- Core: FDSP2 logarithmic branch labels, branch functions, and germ
  independence extracted from FDSP2_HYPERTRANSCENDENCE_GERMS.
- DomainGeometry: common connected open branch half-plane and codiscrete
  filter facts.
- BranchHolomorphy: analyticity of the selected branch-value functions.
- GermTransferPrelude: right-half-plane/codiscrete zero equivalence.
- PolynomialGermCompatibility: multivariate polynomial evaluation on germs
  and analytic relation transfer.
- AnalyticZeroSets: countability of zeros of a nonzero analytic function.
- PolynomialCountability: countability of rational polynomial tests on a
  countable index type.
- CountableExclusion: simultaneous countable analytic zero exclusion.
- PolynomialExclusion: rational-polynomial specialization interface.
- PolynomialHolomorphy: analyticity of polynomial evaluation.
- PolynomialExclusionComplete: one exceptional set for all rational
  polynomial tests.

## Separation from the historical package

The modules are placed under the namespace
NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation and imported as
FDSP2_ANALYTIC_FOUNDATION.*. The active classical Schanuel package has no
module import edge to PARTIAL_SCHANUEL.*.

The historical Ax-oriented source tree is preserved. These extracted files
are a source-level copy of its Ax-independent analytic support layer; no
native equivalence or compilation claim is made by the extraction itself.

## Evidence boundary

This is PRELEAN source organization only. No Lean execution, native E-worker
submission, kernel audit, conditional formal closure, or final certification
is claimed.
