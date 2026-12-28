# Peng’s cubic convolution bound in Lean

The requested coefficient is `2002927 / 1000000`. The general finite-sequence theorem still has **one numerical hypothesis**. The arithmetic programs pass outside Lean. No Lean theorem in this package claims that those programs prove the hypothesis.

## Fastest way to inspect the result

Open [Analytic.lean](Analytic.lean) and search for `theorem bound_of_scalar` at the end. This is a standalone Mathlib file assembled from 39 project modules. It contains the analytic proof, the exact four rows, the interpolation table, and the proof of the positive-shift inequality. Use it separately from the modular files, since it declares the same objects.

The definitions `A`, `E3`, and `C` in [PengCore.lean](PengCore.lean) are the finite sums in the [problem statement](https://lefttosolve.com/p/arxiv-2606.27606). The variables are a cutoff `N` and a nonnegative sequence `x` that vanishes for indices above `N`. Index zero contributes to none of these sums.

The conclusion is

```lean
C N x ≤ (2002927 / 1000000) * A N x * E3 N x
```

[Square.lean](Square.lean) defines the remaining hypothesis `Peng.Cert.ScalarTest`. It requires strict positivity on the entire real interval from 1 to 640 of

```
4 X Y − max(0, d² − X − Y)²
```

Here `X` and `Y` are the squared forward and reciprocal terms, and `d` is the part of the demand remaining after the four Gaussian rewards. The theorem `sqrt_test` proves that the strict test implies positivity of both terms and the required square-root comparison. The auxiliary estimates `interp_le_m_near` and `reciprocal_nonneg` are proved in Lean. The ratio tail above 640 is handled by [Tail.lean](Tail.lean) and [Endpoint.lean](Endpoint.lean).

## What is closed

* `Peng.Cert.positive_shifts` proves the cubic autocorrelation estimate for every nonnegative finitely supported sequence on the integers. The rational constant is `324761 / 1000000`. This slight relaxation of the constant in the original analytic note allows a finite transport proof. It preserves the target coefficient in all three external interval checks.
* [Chains.lean](Chains.lean), [Layers.lean](Layers.lean), [Positive.lean](Positive.lean), and [Majorization.lean](Majorization.lean) prove the weighted rearrangement and the comparison of sums of cubes. [RampsCheck.lean](RampsCheck.lean) uses kernel reduction for 3,073 reference weights and 6,146 bounds. The transport proof constructs the quantile pieces, evaluates their areas, and bounds the packing of signed separation bins. [Peng.lean](Peng.lean) assembles that construction.
* [WalkJensen.lean](WalkJensen.lean), [Coupling.lean](Coupling.lean), [Integrate.lean](Integrate.lean), and [Reassembly.lean](Reassembly.lean) handle the walk, empty windows, integration over log scale, and summation with the exact coefficient.
* [Bounded.lean](Bounded.lean) proves the target without the numerical hypothesis for all `N ≤ 34`, for at most 29 positive entries among indices 1 through `N`, and for the explicit concentration condition `longMass N x 29 34 ≤ (3257 / 9570) * A N x * E3 N x`. It also proves a necessary progression condition for any violation. [RunBound.lean](RunBound.lean) contains the previously extracted general bound of 2.00924.
* [Gaussian.lean](Gaussian.lean) proves an auxiliary polynomial approximation bound of `10⁻²⁰` for the averaged Gaussian at every positive width. This is available for work on the missing interval proof.

## What remains

[Single.lean](Single.lean) refines the open estimate into `Samples` on 51,643 rational cells. The local statement uses continuity on the closed cell, differentiability on its interior, and a strict midpoint estimate against the derivative on that interior. [Midpoint.lean](Midpoint.lean) proves the passage to the whole interval. The corresponding Arb calculation is [replay/square.py](replay/square.py). The missing step is a formal proof of these analytic inequalities or a direct proof of `ScalarTest` by another route.

[Partition.lean](Partition.lean) provides an alternate sufficient condition `AllCells` on the first checker’s 51,632 cells. It uses five margins. Proving either sufficient condition would finish the universal theorem. Neither external check is imported as an axiom.

## Verification record

The [module log](checks/modules.txt) identifies all 52 Lean sources checked directly against cached Mathlib on Lean 4.33.1. The [axiom audit](checks/audit.txt) includes the hypotheses. The [standalone run](checks/standalone.txt) used Lean 4.33.0 and Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. The [external logs](checks/arb.txt) cover three runs using 51,632, 51,640, and 51,643 cells. These runs refer to the rational transport coefficient used in the Lean code.

## Replay

The modular project pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In an extracted copy with Lake and Git installed, run

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

For the standalone implication run `lake env lean Analytic.lean`. The command prints the theorem type and its axiom dependencies. `#print axioms` reports axioms used in a proof. Hypotheses must be read from the theorem type.

For the numerical calculations use Python 3.11 or later with `python-flint==0.9.0`. From the project root run

```sh
python -I replay/data.py
python -I explore-audit/young_reference.py
python -I replay/verify.py
python -I replay/crosscheck.py
python -I replay/square.py
python -I replay/mesh.py
python -I replay/assemble.py
```

The Python checks use the same Arb arithmetic library. They give reproducible evidence for the numerical step. The final script validates the standalone source against the module sources.

## Origin

The window strategy follows Cameron-Lyons’ notes 2981638 and 2981640 on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=arxiv-2606.27606). The finite transport argument is motivated by [Barthe’s transport proof](https://arxiv.org/abs/math/9704210). Its finite formulation is described in [young_reference.py](explore-audit/young_reference.py). The question is [Peng, Problem 3.4](https://arxiv.org/abs/2606.27606). The conjectured factor 2 remains outside the conclusions of this package.
