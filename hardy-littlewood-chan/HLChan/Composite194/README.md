# Composite crossing and the Chan mean square

PreLean revision 2, 27 December 2026. Prepared for the existing `hardy-littlewood-chan` package on `randogelist/attack-on-stokes`, branch `main`. Paths are relative to the repository. The package supplies Lean and Mathlib v4.33.0 and `HLChan.Spine.ChanDischarge`.

**Status.** This archive contains source candidates. Static review and finite arithmetic checks have been performed. No Lean compilation, kernel check or CI submission was performed for this revision. The uniform estimate is open.

## Primary target

The independent module `HLChan.Composite194.Spine.CompositeCrossing` contains the following declarations in `MasterPackage.HardyLittlewood.Composite194`.

| Declaration | Proposed statement |
| --- | --- |
| `COMPOSITE_CROSSING_IFF_WX01` | Equivalence of the integer criterion (203) and native WX01. |
| `HARDY_LITTLEWOOD_OF_COMPOSITE_CROSSING` | A single premise, (203), implies the weighted fixed-shift theorem and the ordinary prime-tuple asymptotic. |
| `CROSSING_GRID_IFF_WX01` | The intermediate criterion before removing starts supported only on prime powers. |

This module has no import of Comparison, ArithmeticGap, ArithmeticTransfer or WideGrid. Its proposed native target is `+HLChan.Composite194.Spine.CompositeCrossing:leanArts`. The complete target `+HLChan.Composite194.main:leanArts` includes the fixed-anchor route and all the earlier declarations.

## What the integer bound measures

Use X = t² and all dyadic widths B ≤ X. For each admissible gap set take one representative every t translations, with the exact last partial-cell weight. Only starts having an entry with at least two distinct prime divisors contribute to the crossing sum. The least qualifying offset can depend on the start. Each start contributes once even if several offsets qualify. The centering sum uses every start.

The row is evaluated as a rational number using finite sums of reciprocals in place of logarithms. Write u/v for the reduced, nonnegative energy including k!, the multiplicities and the squares of the signed rows. For each fixed k ≥ 2 and j ≥ 1 the required bound, uniformly in B and eventually in t, is

    u^j ≤ X (v X B^k)^j.

The definitions are specifications. The harmonic approximation can require very large denominators. No claim about efficient numerical evaluation is made.

## Source guide

| Modules under Spine | Role |
| --- | --- |
| Bounds, Grid, Norm | Integer powers, square and width rounding, and weighted square norms. |
| Kernel, Cutoff, Data, Rows, Cells | Kernels (119) and (175), the deletion region, admissible cells, the two rows of (194) and the injection into zero-based shift sets. |
| Translation, Length, Widths, Lift | Exact translation of the original error and passage between the square grid and all lengths and widths. |
| Cover, Obstruction, Variation, Representative | Identify every omitted pattern as obstructed, bound its error, and control the two short end intervals created by translation within a cell. |
| Harmonic, RationalRow, Quotient, CrossingTest | Rational logarithms, residual error at most one, reduced-denominator power test and the unrestricted crossing criterion. |
| PrimePowers, RoughDomination, CrossingSize, CompositeCrossing | Bound removed terms by a nonnegative difference controlled by the existing rough-weight estimate. This gives the proposed one-premise endpoint. |
| Pairs, Comparison, Twins | One-width pair recovery, the earlier analytical parameters and the factor 4 in the B = 4 specialization. |
| RationalSample, WideGrid, ArithmeticGap, ArithmeticTransfer | Match the normalized integer row of (194) within one, compare signed rows before squaring and express the two transfer obligations arithmetically. |

## Fixed-anchor route

The sum in (194) prescribes its anchor in advance. The new moving-entry criterion (203) does not assume (194). On the earlier route, `compare_iff_transfers` states that `ARITH_COMPARE` is equivalent to the conjunction of `WideRecovery` and `SignedComparison`. This equivalence has a proof draft. The underlying comparison remains unformalized. Accordingly `HARDY_LITTLEWOOD_OF_194_OF_COMPARE` takes both `ARITH_COMPARE` and `ARITH_194`.

The B-Tier note gives the formulas and proofs in §§52–55. There is one open mathematical estimate, WX01, with several equivalent paper formulations.
