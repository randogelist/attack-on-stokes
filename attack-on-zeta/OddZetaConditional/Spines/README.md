# Finite ζ(7) arithmetic spines

This directory separates the fixed external-q = 13 calculation at K = 182 into arithmetic edges and explicit connections. It is the finite diagnostic from `Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md`; it does not supply arbitrarily large carry witnesses.

## First spine

| Part | Source module | Mathematical endpoint |
| --- | --- | --- |
| E1 | `Zeta7ThirteenHankel` | The explicit reduced Hankel determinant equals 11 in ZMod 13. |
| E2 | `Zeta7ToyLeadingValuation` | The explicit pole/gap leading-coefficient product has 13-adic valuation 2268. |
| B1 | `Zeta7ThirteenNormalizationBridge` | Connecting E1 and E2 gives normalized determinant valuation −2281 and a denominator divisible by 13^2281 for a lift satisfying the stated reduction identity. |

B1 imports both edge modules. It also proves an unconditional specialization to the explicit integer residue model. The actual Bernoulli/pole moment matrix still requires its own identification; that hypothesis is visible in `LiftReduction`.

## Admission order and evidence

Publish and submit edges before their connecting bridge. Verify that both endpoint files are present, with their exact reviewed content, in the bridge source revision. Bind each native request to its source commit, module target, and assigned worker. Record native completion from the matching terminal diagnostic, including run and attempt.

The ledger [ADMISSION_20261206_1352.json](ADMISSION_20261206_1352.json) retains immutable request IDs, failures, corrections, exact source readbacks, and paired native results. Two successful matching bridge checks on workers 07 and 08 permit the requested intermediate bridge signal. Submission alone does not permit that signal. A native work pass has its stated finite scope; production database admission and final certification remain separate.

The source targets use Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. All Lean execution belongs to the assigned native workers. The assistant prepares and statically inspects source only.

## Continuing the moment identification

| Part | Source module | Mathematical endpoint |
| --- | --- | --- |
| E3 | `Zeta7ToyPolynomialQuotient` | The actual monic quotient is X^(65+n) plus 169 times an integer polynomial. |
| E4 | `Zeta7ToyBernoulliResidue` | Von Staudt–Clausen gives all-degree scaled integrality and the 25 actual monomial residues. |
| E5 | `Zeta7ToyPoleValuation` | Exact derivative-product valuation 24/25 and actual harmonic/pole bounds; constant residue is zero or has valuation at least 123. |
| B2 | `Zeta7ToyPolynomialMomentBridge` | The actual quotient's polynomial-part moment has the required scaled Hankel residue. The source and paired requests are published; native admission remains pending. |

E3 and E4 are published and submitted before B2 is published. Both endpoint files must be read back in B2's source revision before its own requests. The subsequent connection of the pole terms and the common integral matrix lift is open. The passage from this fixed finite example to a cofinal family is a distinct mathematical obligation.

## First completed bridge

B1 has matching fresh native build completions on workers 07 and 08, run [47658673716](https://github.com/randogelist/test/actions/runs/47658673716), attempt 1, at source [87a3d26ce1678309e22c97332645d5f886c55658](https://github.com/randogelist/attack-on-stokes/commit/87a3d26ce1678309e22c97332645d5f886c55658). Both exits are 0. The requested intermediate signal was emitted for B1 only. Its exact scope is the finite normalization bridge, including the explicit residue-model specialization and the stated integral-lift reduction hypothesis.

## Current checkpoint

| Part | Native evidence at its active source |
| --- | --- |
| E1 | Matching successful fresh builds on 07 and 08. |
| E2 | Matching successful fresh builds on 07 and 08. |
| B1 | Matching successful fresh builds on 07 and 08; intermediate signal emitted. |
| E3 | Degree-proof corrections published; paired requests submitted; new results unobserved. |
| E4 | Cast and inverse corrections published; paired requests submitted; new results unobserved. |
| E5 | Cast and finite-sum corrections published; paired requests submitted; new results unobserved. |
| B2 | Unchanged bridge resubmitted against corrected E3 and E4; new results unobserved. |

Every observed failure and its source remains in the ledger. Pending or unavailable results are not passes. Production database admission, final certification, and a cofinal ζ(7) argument are not supplied by this checkpoint.
