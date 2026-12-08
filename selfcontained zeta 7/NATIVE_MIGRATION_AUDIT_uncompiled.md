# ZETA7 native-import migration audit

Status: NOT NATIVE — static audit and migration plan only.
Pinned toolchain: Lean 4.33.0.
Scope: 13-module copied B11 receiver closure in selfcontained zeta 7/Zeta7Spine.

## !NATIVE! completion contract

Do not mark the package !NATIVE! until:
1. No final package source imports Mathlib.*.
2. No final source refers to Mathlib-supplied declarations unless a native replacement is implemented and proved.
3. The native zeta-seven value is identified with the standard riemannZeta(7) value by a theorem; an abstract replacement target is insufficient.
4. RE-01 through RE-04 remain explicit and non-circular.
5. The exact package builds on a fresh Lean 4.33.0 compiler with no prior package/dependency build outputs on an explicitly assigned E: worker.
6. Source commit, package, target, worker and terminal native result are exactly bound.

A vendored Mathlib source tree compiled from scratch is source-native, not Mathlib-independent. The existing fresh-build.sh represents only that weaker route.

## Direct import inventory

There are 18 distinct direct Mathlib imports in the 13-module closure.

| Module | Imports | Native replacement scope |
|---|---|---|
| RecoveryRateBudget | Analysis.SpecialFunctions.Log.Basic; Tactic.Linarith; Tactic.NormNum | Real logarithm, real inequalities, exact rational constant arithmetic |
| FactorBudget | Analysis.SpecialFunctions.Log.Basic; Tactic.Linarith | Log product/order and exponential contraction |
| PolynomialLattice | RingTheory.Polynomial.ScaleRoots; NumberTheory.Real.Irrational; Tactic | Integer polynomials, degree, evaluation, rational lattice floor, irrationality receiver |
| QuadraticDecay | Analysis.SpecialFunctions.Log.Basic; Tactic | Real log/exp laws, exponential contraction, Archimedean threshold |
| CanonicalNormalization | Algebra.GCDMonoid.Finset; Algebra.GCDMonoid.Nat; Algebra.Polynomial.OfFn; Algebra.Polynomial.Eval.Coeff; Data.Rat.Lemmas; Data.Rat.Cast.Order; Data.Real.Basic; Tactic | Rational coefficient denominators, LCM, polynomial coefficient API, casts, absolute leading normalization |
| AffineMomentDeterminant | Algebra.Polynomial.Div; Data.Real.Basic; LinearAlgebra.Matrix.Polynomial; NumberTheory.Bernoulli | Rational polynomials, finite division, Bernoulli values, matrix determinant, real evaluation |
| ZetaSevenBridge | NumberTheory.LSeries.RiemannZeta | Standard Riemann-zeta definition and real-part bridge |
| SquareBudget | Analysis.Complex.ExponentialBounds; Tactic | Log constants, exponential bounds, positivity and nonlinear arithmetic |

Project-local imports between these modules remain valid native source dependencies.

## Core boundary verified against Lean 4.33.0

The Lean core source contains Int and Rat foundations (including
Init.Data.Int.Basic and Init.Data.Rat.Basic). The corresponding
Init/Data/Real source directory is absent. Thus the current package's real
field and real analysis are not available by changing Mathlib.Data.Real.Basic
to an Init.* import.

The repository's MMSMFoundation source cutout can be built from source, but
it retains Mathlib declarations and is not a Mathlib-independent replacement.

## Ordered migration programme

### N01 — integer/rational polynomial kernel
Create a core-only finite coefficient representation using Lean Int, Rat,
and finite lists/vectors. Prove coefficient lookup, support/degree,
addition/multiplication, Horner evaluation, exact denominator clearing,
integer evaluation after multiplying by the denominator power, and the
rational polynomial floor. Avoid reproducing the entire Mathlib Polynomial API.

### N02 — native real completion
Construct a genuine complete ordered field over the core rationals (or an
equivalent verified real-number representation), with an injective rational
embedding, order, absolute value and powers. An abstract ordered field
parameter without identification with the standard real numbers is not enough.

### N03 — native log/exp
Over N02, implement or construct logarithm and exponential and prove the exact
laws consumed by the receiver: positivity, monotonicity, log products/powers,
exp-log, exponential contraction and threshold lemmas. Replace Mathlib tactic
automation with explicit core proofs or small native arithmetic procedures.
Analytic estimates not proved here remain explicit RE inputs.

### N04 — finite polynomial matrices and determinants
Define determinants by finite signed permutation sums. Prove evaluation
homomorphisms, degree bounds, affine pencil expansion, constant/top
coefficient identities and the nonvanishing/leading-coefficient results.

### N05 — Bernoulli/harmonic moment layer
Define the Bernoulli sequence in the native rational layer and prove the
finite recurrence and identities required by the actual moment matrix.
Preserve exactly (-1)^n * choose(2*n+7,5) * B_(2*n+2) / 6, the residue
formula and the finite harmonic sums.

### N06 — standard ZETA7 identification
Construct zeta(7) in the native real completion from its rational series
(or equivalent convergent definition); prove convergence and identification
with the standard riemannZeta(7) interpretation. Renaming an abstract
target is not a valid replacement.

### N07 — assemble the B11 receiver
Port the exact cofinal recovery margin, analytic decay composition and
integer-polynomial lattice contradiction to N01–N06. Keep RE-01 through
RE-04 explicit and prove the final conditional theorem with no global axiom,
sorry or admit.

## Invalid shortcuts

Copying Mathlib sources under another folder, narrowing an umbrella tactic
import, using an abstract real/zeta target without a standard-zeta
identification, assuming irrationality in an RE field, or compiling the old
B11 receiver with its Mathlib imports does not establish !NATIVE!.

## Evidence

- 13-module source closure inventoried.
- 18 direct Mathlib imports identified.
- Core Int/Rat availability checked.
- Core Real replacement unavailable.
- N01–N07 not yet implemented.
- Fresh-source build route is not Mathlib-free.
- No native completion signal is claimed.
