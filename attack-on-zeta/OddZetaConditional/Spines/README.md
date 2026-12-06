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

The next independent edges address the actual monic quotient modulo 169, scaled Bernoulli moment residues from von Staudt–Clausen, and the pole derivative/residue valuations. Their connection must wait until the required endpoint sources exist. The remaining passage to a cofinal family is a distinct mathematical obligation.
