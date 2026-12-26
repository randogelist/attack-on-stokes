# Lih–Wang #02 | Native precompile and cross-index

The work-check target is `+LihWang.CrossIndex:leanArts`. It imports
[main.lean](LihWang/main.lean) and all nine [proof modules](LihWang/Spine).
The declarations in [CrossIndex.lean](LihWang/CrossIndex.lean) are requested
by name so that the native compiler reports their types. This is a source
index. The build status belongs to the individual scheduler receipt.

## Exact scope

The [public question](https://lefttosolve.com/p/minc-lih-wang-permanent-convexity-inequality)
uses [this Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/aab9947afedf3433afc50e54e0703b5433afbeda/statements/minc-lih-wang-permanent-convexity-inequality.lean#L34).
Its three doubly stochastic conditions and its uniform matrix are written
out locally as `DS` and `J`. The external declaration is never imported.

Let t = 1 − α. The coefficients in this package are those of the **unnormalized**
permanent along the line. In terms of the paper notation, `coeff A k` is
per(J) gₖ and `scale A` is per(J) ‖A − J‖²_F. The variance uses the sum of
entrywise squares. The support concerns rows or columns of A − J, not rank.

| Paper result | Native declaration in LihWang | Scope |
|---|---|---|
| 128r² | `chord128`, `curvature128` | Full chord with coefficient 3/10 and formal curvature bound 3/5 |
| 32r² | `chord32` | Full chord with coefficient 1/12 |
| 16r² | `chord16`, `lih_wang_of_cycles` | Half chord with coefficient 1/20 and the original weak inequality under the sparse and coefficient hypotheses |
| Both orientations | `main`, `Cutoffs` | Transfers through transposition. The case r ≤ 1 follows separately via `one_row_cutoffs` |

The manuscript is indexed by the labels BX02g through BX02k in
`LIH_WANG_B-TIER.txt`. [The earlier R4-A05 and R4-A06 estimates](../B-Tier/R04-01-11.txt#L63-L114)
provide the baseline. A conditional transfer leaves the unrestricted conjecture open.

## Dependency map

| Paper | Source | Contribution |
|---|---|---|
| BX02g, (2)–(3) | [Rows](LihWang/Spine/Rows.lean) | `X_col_sum_on`, `X_abs_le`, `X_row_mean_abs_le`, `eq_J_of_one` |
| BX02g, (4) | [Expansion](LihWang/Spine/Expansion.lean) | `line_eq_sum` expands the actual permanent using subsets, `coeff_vanish` removes degrees above r |
| BX02g–h, (5)–(6) | [Bridge](LihWang/Spine/Bridge.lean) | `scaled_square_sum`, `signed_cube_sum` and the three explicit inputs detailed below |
| BX02i, (7)–(8) | [Bounds](LihWang/Spine/Bounds.lean) | `derangementWeight` uses the cycle recurrence. Squared induction gives `derangementWeight_product_le` with 13/40 |
| BX02i, (9) | [Rate](LihWang/Spine/Rate.lean) | `rate_bound` and `weighted_to_geometric` give the scalar comparison. `geometric_of_cycles` specializes it in Bridge |
| BX02i–k | [Tail](LihWang/Spine/Tail.lean) | `linearTail`, `geoTail`, `curveTail` use finite telescoping with nonnegative remainders |
| BX02j–k, (10) | [Chord](LihWang/Spine/Chord.lean) | `monomialGap`, `polyGap` and the weight bounds cancel the first two degrees |
| BX02j–k | [Transfer](LihWang/Spine/Transfer.lean) | `bracket_full`, `bracket_half`, `curvature_bound` give the algebraic estimates |
| BX02j–k | [Cutoffs](LihWang/Spine/Cutoffs.lean) | Applies all three numerical bounds to the coefficients of the actual matrix |

## Remaining formal obligations

All three fields of [CycleInput](LihWang/Spine/Bridge.lean) are hypotheses.
Each is about the specific coefficient function from Expansion.

1. `quadratic` requires the exact distinct-index second moment, with
   2(n−1) coeff(A,2) = n scale(A).
2. `cubic` requires the corresponding third moment. Its sign estimate
   follows from the entrywise lower bound once the identity is supplied.
3. `weighted` requires the double distinctness cancellation, the
   interpretation of the recurrence as a sum over derangements, the
   distinguished column cycle estimate and the falling-factorial lower
   bound. The inequality has been cleared of denominators using the
   quadratic identity. The range is only 3 ≤ k ≤ r.

The curvature declaration bounds the explicit twice-differentiated
coefficient sum. Identifying that sum with an iterated analytic derivative
is separate. The chord proofs use only finite algebra and need no such
identification. The package supplies no unrestricted Lih–Wang theorem.

## Native sources

The [local Lean 4.33 foundation](../../LeanCutout/NativeMathlib/Mathlib433/lakefile.toml)
resolves to [MMSMFoundation](../../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib).
The relevant native declarations include
[Matrix.permanent and Matrix.permanent_transpose](../../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Matrix/Permanent.lean),
[Finset.prod_add](../../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/BigOperators/Ring/Finset.lean),
[Finset.sum_range_succ'](../../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean)
and [Real.sq_sqrt](../../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/Real/Sqrt.lean).
Only the standard immutable native worker request is intended. Compiled
outputs stay on E. No worker result is asserted by this source revision.
