# Native finite arithmetic and an explicit AHVR envelope for zeta three

Branch: `main`. Target: soft A-Tier.
Verified finite-stage source: `a04b6f559381c01a39841190a220f21ed0e850f5`.
Current recorded result: **both finite-r2 targets passed with native build exit 0**.
The finite-r1 failures below are retained as immutable history.
The finite stage follows passed first-stage source
`86ffad368e3ffca6ed3691da3e60e3766d86eb46`.
Worker: `leaner-e-08`.
Package: `attack-on-zeta`.
Toolchain: `leanprover/lean4:v4.33.0`.
Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.

| Request identifier | Target |
| --- | --- |
| `zeta3-native-finite-20261206-e08-r1` | `+OddZetaConditional.Zeta3Native.NativeWorkCheck:leanArts` |
| `zeta3-native-finite-compat-20261206-e08-r1` | `+OddZetaConditional.Zeta3Native.ArithmeticCompatibilityWorkCheck:leanArts` |

These finite-r1 requests were published at Test request commit
`f0b1ca1b03f35f197d4766cce55b73888dfc11c6` and inspected under
[workflow 47691132055](https://github.com/randogelist/test/actions/runs/47691132055).
Both builds stopped at the same `ExplicitEnvelope.lean` argument error. The
finite arithmetic and receiver modules compiled before that failure, but the
complete finite-stage gate and endpoint audit were not reached. Section 6
records the exact failures, the one-line repair, and its matching r2 passes.

The prior requests remain immutable. Their subsequent inspected results
established native work passes for both first-stage targets at source
`86ffad368e3ffca6ed3691da3e60e3766d86eb46`; see
[NATIVISATION.md](NATIVISATION.md). That was the complete passed source before the finite stage. The earlier soft-A source
`9255d9ee1617c63af752e086184b21ecd7d38146` and its r4 evidence are also retained.
The finite-r2 repair has its own matching successful evidence in section 6;
neither earlier pass is relabeled to cover it.

## 1. Replaced edges

| Previous selected dependency | Native implementation |
| --- | --- |
| `Nat.lcmUpto` from the broad Chebyshev module | `FiniteDenominator`: the actual finite LCM of `Icc 1 n`, with a positivity proof |
| `Chebyshev.psi` and its LCM identity | `FiniteArithmetic`: the literal Mangoldt sum and the full finite factorization/reindexing proof |
| Generic logarithmic little-o theorem from `Pow.Asymptotics` | `ExplicitEnvelope`: a cubic Taylor inequality and an explicit sufficient cutoff |
| A ten-digit upper certificate for `exp 1` from `ExponentialBounds` | The finite exponential-tail bound at order two, giving `exp 1 <= 11/4` |
| The previous literal/LCM adapters | `NativeLiteralBridge` and `NativeLCMArithmetic`, composed with the same cofinal irrationality receiver |

The selected project import closure contains no direct import of
`Mathlib.NumberTheory.Chebyshev`, `PrimeCounting`, `Primorial`, `AbelSummation`,
`Pow.Asymptotics`, `ExponentialBounds`, or the whole `Mathlib.Tactic` umbrella.
This is a static project-source inventory. Other Mathlib foundations retain
their own imports; no total transitive-module count or build-speed claim is made.
The native environment gate additionally requires the Chebyshev and
prime-counting declarations listed below to be absent.

## 2. Finite denominator and exact Mangoldt identity

The existing global denominator name is retained:

```lean
def Zeta3Native.denominator (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id
```

This is the same finite expression underlying the previous `Nat.lcmUpto`.
`FiniteDenominator.lean` supplies its positivity. The Beukers source denominator
and replay identify with it by the same finite LCM expression.

The new statistic is literal arithmetic:

```lean
def Zeta3Native.FiniteArithmetic.psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊,
    ArithmeticFunction.vonMangoldt n
```

The finite identity now has its own proof in the package:

```lean
theorem Zeta3Native.FiniteArithmetic.log_denominator_eq_psi (n : ℕ) :
    Real.log (Zeta3Native.denominator n : ℝ) =
      Zeta3Native.FiniteArithmetic.psi (n : ℝ)
```

`FiniteDenominator` and `FiniteArithmetic` compiled successfully in the
finite-r1 build. The later failure prevented the new whole-target axiom gate
from checking this source together with the envelope and closed endpoints.

The proof proceeds entirely through finite arithmetic:

1. The exponent of a prime `p` in the interval LCM is `Nat.log p n`.
2. Its prime factors are exactly the primes in `Finset.Icc 1 n`.
3. This gives the finite product of those prime powers.
4. The Mangoldt sum is reindexed over their disjoint positive powers.
5. Taking the logarithm of the finite product yields the sum.

The auxiliary prime set is a private finite interval filtered by primality.
It does not use `Nat.primesLE`, whose defining module would import the
prime-counting infrastructure again. All helpers except the statistic and
the identity are private. The finite proof is adapted from the pinned
[Mathlib Chebyshev source](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/Chebyshev.lean),
with its author and license attribution retained.

The receiver uses the resulting budget theorem:

\[
a>0,\qquad kc\le\log a,\qquad\psi(n)\le cn
\quad\Longrightarrow\quad d_n^k\le a^n.
\]

Its proof compares logarithms of the positive powered quantities and applies
the finite identity. The cubic instance is passed to the existing cofinal
denominator receiver.

## 3. Explicit AHVR error threshold

The new envelope module is generic in a real function `f`. Suppose `L,C >= 0`
and, for every `x > 1`,

\[
|f(x)-x|\le C(L+\log x)^2\sqrt{x}.
\]

For every `epsilon > 0`, define the sufficient threshold

\[
X_0(L,C,\varepsilon)
=\exp\!\left(\max\left\{1,L,\frac{192C}{\varepsilon}\right\}\right).
\]

The module's pointwise target conclusion is

\[
x\ge X_0(L,C,\varepsilon)
\quad\Longrightarrow\quad
|f(x)-x|\le\varepsilon x.
\]

This comes from the elementary cubic Taylor lower bound:

\[
\frac{(\log x)^3}{48}
=\frac{(\log x/2)^3}{3!}
\le e^{\log x/2}
=\sqrt{x}.
\]

Since the cutoff gives `L <= log x` and `192*C <= epsilon*log x`,

\[
(L+\log x)^2\le4(\log x)^2,
\qquad
4C(\log x)^2
\le\varepsilon\frac{(\log x)^3}{48}
\le\varepsilon\sqrt{x}.
\]

Multiplying the final estimate by `sqrt x` proves the relative error bound.
The finite Taylor provider is `Real.pow_div_factorial_le_exp` in the pinned
[exponential source](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Complex/Exponential.lean).

The pointwise theorem is `ExplicitEnvelope.abs_sub_le_of_exp_threshold`.
Its supplied proof body uses the displayed cutoff directly, and the eventual
adapter targets `f(x) <= (1+epsilon)*x` eventually. This envelope module is the
location of the finite-r1 argument failure; the repaired envelope and full
finite-r2 targets subsequently passed as recorded in section 6. No logarithmic
little-o theorem is used by this envelope proof.

The threshold depends on the raw input's actual constants. Their existential
availability does not by itself provide concrete numerical values for `L` and
`C`; this stage does not claim an evaluated numerical cutoff.

## 4. A rational numerical margin

The receiver retains the convenient denominator base 21. Its margin is now
derived from the finite exponential remainder bound at `x=1`, order `n=2`:

\[
e\le1+1+\frac3{2\cdot2}=\frac{11}{4},
\qquad
e^3\le\frac{1331}{64}<21.
\]

Consequently `1 < log(21)/3`, as required. This replaces the previous decimal
certificate while preserving the original 7/8 contraction. The proof uses
`Real.exp_bound'` from the same lower-level exponential source.

## 5. The selected native composition

The historical raw predicate and all five underlying definitions in
`ArithmeticInput.lean` are unchanged. `NativeLiteralBridge` contains the exact
principal-character finite-sum identification with `FiniteArithmetic.psi` and
the adapter passing the same constants to `ExplicitEnvelope.SquareRootErrorBound`.
The finite-r1 failure blocked verification of the full composition through
this envelope-dependent module.

`NativeAHVR` uses `epsilon = log(a)/3 - 1`. Any positive base with a positive
margin supplies the eventual finite-sum budget, hence the denominator bound.
The base-21 specialization feeds the cofinal receiving theorem:

\[
\begin{gathered}
\text{principal raw AHVR estimate}
\Longrightarrow
\text{explicit finite-sum budget}
\Longrightarrow
d_n^3\le21^n\ \text{cofinally},\\
0<J_n\le2\zeta(3)24^{-n},\qquad
d_n^3J_n\in\mathbb Z\zeta(3)+\mathbb Z
\Longrightarrow
\zeta(3)\notin\mathbb Q.
\end{gathered}
\]

The Beukers integral and polynomial proofs remain attached. This stage leaves
the selected `SoftA` declarations, raw axiom, and their exact types unchanged.
It adds no project axiom and changes no historical evidence record.

## 6. Compatibility and native checks

`BeukersCompatibility.lean` is separate from the selected proof. It proves:

```lean
Zeta3Native.denominator_eq_mathlib (n : ℕ) :
  Zeta3Native.denominator n = Nat.lcmUpto n

Zeta3Native.FiniteArithmetic.psi_eq_chebyshev (x : ℝ) :
  Zeta3Native.FiniteArithmetic.psi x = Chebyshev.psi x
```

It also preserves the old `Zeta3Beukers.denominator_eq_lcmUpto` declaration
with the same statement and `rfl` body. That compatibility declaration has
moved out of the selected Beukers source module so the selected proof need
not import Chebyshev to state it.

The arithmetic-compatibility target imports this adapter, the legacy arithmetic
module and the selected soft-A check. Thus object equality and shared declarations
are checked separately from the selected import boundary.

The primary `NativeWorkCheck` retains the sole-project-axiom gate and additionally
checks the finite identity and explicit threshold for standard Lean axioms only.
It requires these old declarations to be absent from the selected environment:

- `Nat.lcmUpto`, `Nat.primesLE`, `Nat.primeCounting`, and `Chebyshev.psi`;
- the old mixed-provider StrongPNT input and envelope adapter;
- the retained-Beukers, legacy raw-estimate, and sharp-donor standing axioms.

The completion marker was not reached by either finite-r1 request and was
observed in the successful finite-r2 native job:

```text
ZETA3_FINITE_ARITHMETIC_EXPLICIT_ENVELOPE_CHECK_COMPLETE
```

### Observed finite-r1 results

| Request | Job | Native result | Finished at UTC | Evidence |
| --- | --- | --- | --- | --- |
| `zeta3-native-finite-20261206-e08-r1` | [146213683959](https://github.com/randogelist/test/actions/runs/47691132055/job/146213683959) | FINISHED, exit `1` | `2026-12-06T19:24:55.128648+00:00` | [Native receipt](evidence/zeta3-native-finite-20261206-e08-r1.json) |
| `zeta3-native-finite-compat-20261206-e08-r1` | [146213683969](https://github.com/randogelist/test/actions/runs/47691132055/job/146213683969) | FINISHED, exit `1` | `2026-12-06T19:27:54.056937+00:00` | [Compatibility receipt](evidence/zeta3-native-finite-compat-20261206-e08-r1.json) |

Both receipts bind to source `f601635fdc871a8daa4be7c17443d34f41e8debe`,
Test request commit `f0b1ca1b03f35f197d4766cce55b73888dfc11c6`, workflow run
`47691132055`, and worker `leaner-e-08`.

The only reported build failure in both jobs was at `ExplicitEnvelope.lean:53`:
the call to `Real.pow_div_factorial_le_exp` supplied a `div_nonneg` proof where
the pinned theorem expected its explicit real argument `x`.

The inspected successful module builds include:

- `FiniteDenominator`, `FiniteArithmetic`, and `NativeLCMArithmetic`;
- `BeukersCutout`, `BeukersSource.LinearForm`, and `BeukersSource.Basic`;
- `BeukersReplay` and `NativeReceiver`;
- `BeukersCompatibility`, additionally in the compatibility job.

These module results provide evidence for the completed finite-LCM/Mangoldt
cut and retained receiving proofs. They are not a pass of either complete
finite-stage target. The new finite import/dependency gate and the current
closed-endpoint axiom audit were not reached.

### Verified finite-r2 repair

The local repair supplies `(x := Real.log x / 2)` to the failing
`Real.pow_div_factorial_le_exp` call. This is the only Lean source change in
the repair batch. The threshold statement, finite arithmetic and selected
AHVRPNT input are retained.

| Request | Job | Native result | Evidence |
| --- | --- | --- | --- |
| `zeta3-native-finite-20261206-e08-r2` | [146217935529](https://github.com/randogelist/test/actions/runs/47692482095/job/146217935529) | FINISHED, build exit `0` at `2026-12-06T19:40:31.066293+00:00` | [Native r2](evidence/zeta3-native-finite-20261206-e08-r2.json) |
| `zeta3-native-finite-compat-20261206-e08-r2` | [146217935456](https://github.com/randogelist/test/actions/runs/47692482095/job/146217935456) | FINISHED, build exit `0` at `2026-12-06T19:38:33.011538+00:00` | [Compatibility r2](evidence/zeta3-native-finite-compat-20261206-e08-r2.json) |

Both bind source `a04b6f559381c01a39841190a220f21ed0e850f5`, Test request
commit `47ab7e9af8bcb3f54b036232a15ff1d4b52dbb36`, run `47692482095`, and
worker08. The repaired envelope and its downstream literal/AHVR/SoftA modules
actually built. The native finite/import-boundary gate and the compatibility
closed-endpoint audit completed successfully.

The finite identity, cutoff, cofinal receiver, and raw adapter printed only the
three standard axioms. Each closed actual-zeta endpoint retained exactly the
selected raw AHVRPNT axiom in addition. This verifies the finite stage, without
promoting it to an unconditional endpoint or final certification.

The subsequent [project receiver](PROJECT_RECEIVER.md) source is a distinct
candidate and needs its own matching result. No assistant-local Lean or Lake
execution was used.

## 7. Remaining native frontier

The selected route still uses Mathlib for finite algebra, factorization,
logarithms/exponentials, real and complex numbers, infinite sums, polynomial
calculus, integration and measure theory, and the actual Riemann-zeta
identification. These foundations are explicit retained dependencies.

The historical AHVR provider application also remains open: the soft-A selector
assumes its principal raw-estimate conclusion directly. This source reduction
does not discharge the historical `ArithmeticHilbertVectorResolvent` hypothesis
or identify the separate sharp critical-line capstone with that raw estimate.
The earlier [provenance record](AHVRPNT_PROVENANCE.md) retains its scope.
