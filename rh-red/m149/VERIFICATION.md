# M149 verification on Leaner 2

This record covers the original trajectory build. The [reduced forward proof](REDUCED_FORWARD.md) supplies the finite comparisons through native evaluation and replaces the grid estimate with two analytic inputs.

The implication from blank nonhalting to Dirichlet GRH has no additional premises. The converse remains conditional. The [Lean source](https://github.com/randogelist/attack-on-stokes/blob/9715ddcd0643c62f871d0802d1c06bfd19e9ebe5/rh-red/weakpnt/RHRedWeakPNT/M149/Trajectory.lean) gives these statements inside `GPArithmetic.M149.Trajectory`.

```lean
theorem halt_iff_violation :
    HaltsOnBlank ↔ ∃ q n, Admissible q n ∧ B q n < A q n

theorem grh_of_nonhalt (h : ¬ HaltsOnBlank) : DirichletLZerosOnLine

theorem nonhalt_iff_grh
    (hg : DirichletLZerosOnLine → GridFormula) (hf : FiniteComparisons) :
    (¬ HaltsOnBlank) ↔ DirichletLZerosOnLine
```

Here `HaltsOnBlank` refers to the literal two-symbol machine. The right side means that for every positive modulus and every Dirichlet character, each zero in the open critical strip has real part $1/2$.

## Native build

| Field | Verified value |
|---|---|
| Source on `randogelist/attack-on-stokes/main` | [`9715ddcd0643c62f871d0802d1c06bfd19e9ebe5`](https://github.com/randogelist/attack-on-stokes/commit/9715ddcd0643c62f871d0802d1c06bfd19e9ebe5) |
| Package | `rh-red/weakpnt` |
| Target | `+RHRedWeakPNT.M149.Trajectory:leanArts` |
| Runner | `Leaner-02` (`leaner-e-02`) |
| Immutable request | [`m149-trajectory-e02-9715ddcd0643-r1`](https://github.com/randogelist/test/blob/8ffec2b0695785ac39953fccd10ed281f31ba427/requests/m149-trajectory-e02-9715ddcd0643-r1.json) |
| Run | [51403200770, attempt 1](https://github.com/randogelist/test/actions/runs/51403200770) |
| Build exit | 0 at 2026-12-23 18:13:02 UTC (8,772 jobs) |

Lean reported only `propext`, `Classical.choice` and `Quot.sound` as axioms for `halt_iff_violation`, `grh_of_nonhalt` and `nonhalt_iff_grh`. The hypotheses shown above are theorem parameters. A successful build leaves them to be supplied for an unconditional equivalence. This record covers the named target and its imports. It does not certify every file in the repository or provide an independent kernel replay.

An [earlier successful build](https://github.com/randogelist/test/actions/runs/51401023518) at [`70d93ae3eade`](https://github.com/randogelist/attack-on-stokes/commit/70d93ae3eadebcfaa35076f32ce60d81d31e1015) checked the original trajectory argument with explicit `Progress`, `QualitativeLower` and forward-estimate hypotheses. The [next successful build](https://github.com/randogelist/test/actions/runs/51402132619) at [`80aa61d5ea6e`](https://github.com/randogelist/attack-on-stokes/commit/80aa61d5ea6e5ec1d5ce09dd278713b850bcd6f8) narrowed the machine premise to `Evaluates` and supplied the qualitative lower bound via the prime number theorem for progressions. The revision above discharges `Evaluates` from the physical tape proof.

## What was established

* [The table](../RHRed/GIGAGP/M149Proof/Machine.lean) has a unique halt transition at state 145 reading zero. [Direct reduction](../RHRed/GIGAGP/M149Proof/Initial.lean) checks both tape lists at step 1,021 for the first comparison and at step 1,093 for the next pair.
* [Comparison](../RHRed/GIGAGP/M149Proof/Comparison.lean), [reset](../RHRed/GIGAGP/M149Proof/Progress.lean) and [successor](../RHRed/GIGAGP/M149Proof/Advance.lean) apply to arbitrary counters in the specified configurations. A strict reversal forces a halt. Each pass makes positive progress in time.
* [The tape proof](../RHRed/GIGAGP/M149Proof/Tape.lean) supplies the [five-pass implementation](../RHRed/GIGAGP/M149Proof/Registers.lean). The theorem `evaluates` shows that every reachable later input with $q+n>2$ reaches a comparison with the correct products. The proof derives diagonal coverage under nonhalting and unbounded checkpoint times under universal success.
* [The arithmetic implication](../weakpnt/RHRedWeakPNT/M149/PrimeLimit.lean) removes the qualitative lower estimate as a premise. The resulting `grh_of_nonhalt` requires only the nonhalting assumption. In particular, if Dirichlet GRH fails, M149 halts.
* The [forward implication](../weakpnt/RHRedWeakPNT/M149/Main.lean) uses two premises from [ForwardExtra.lean](../RHRed/GIGAGP/M149Proof/ForwardExtra.lean). These are the specified explicit-formula bound on $qt+1$ under Dirichlet GRH and all bounded comparisons for $2\le q<100$, $q<n<256$.

## Standalone replays on the same worker

Node.js 24.22.1 and GCC 14.2.0 ran separately from Lean under the `leaner-e-02` account. Reproduction commands are in the [README](README.md#4-replay-and-scope).

| Check | Result |
|---|---|
| [Table comparison](check-table.cjs) | All 298 Lean actions agree with the CSV. |
| [Construction checker](Dirichlet_GRH_149.cjs) | 149 rows regenerated, 432 of 432 specified transitions covered, 1,687 terminal symbolic branches. |
| [C++ tape replay](verify.cpp) | First two input pairs at steps 45 and 1,093. All 4,096 synthetic successors, 62 trial divisions and 16,384 comparisons passed, including 128 equalities. |
| C++ analytic and product checks | All 98 margin lower bounds positive. All 20,041 bounded comparisons strict, 9,996 with matching parity. |
| [Integer weights](check-weights.cjs) | All 20,041 eighth-power weight gaps positive. The smallest gap was 4,439 at $(2,3)$. |
| [Alternative finite range](forward/finite.js) | All 10,751 comparisons passed, 5,355 with matching parity. |

This target does not import the separate native evaluator check in `ArithmeticChecks.lean`. The standalone runs provide evidence for the implementation and the finite boundary. They do not supply Lean proofs of `GridFormula` under GRH or `FiniteComparisons`.
