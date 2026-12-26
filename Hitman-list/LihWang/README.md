# Lih–Wang #02 | Native precompile and cross-index

The new work-check target is `+LihWang.Unconditional:leanArts`.
[Unconditional.lean](LihWang/Unconditional.lean) imports the original
[cross-index](LihWang/CrossIndex.lean) and constructs the three coefficient
inputs in [Centered.lean](LihWang/Spine/Centered.lean). These are proof
candidates. Build status belongs to the individual scheduler receipt.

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
| 128r² | `sparse_chord128` | Full chord with coefficient 3/10 |
| 32r² | `sparse_chord32` | Full chord with coefficient 1/12 |
| 16r² | `sparse_chord16`, `lih_wang_sparse` | Half chord with coefficient 1/20 and the weak inequality |
| Both orientations | `sparse_cutoffs`, `Cutoffs` | Transfers through transposition. The case r ≤ 1 follows separately via `one_row_cutoffs` |

The manuscript is indexed by the labels BX02g through BX02k in
`LIH_WANG_B-TIER.txt`. [The earlier R4-A05 and R4-A06 estimates](../B-Tier/R04-01-11.txt#L63-L114)
provide the baseline. The unrestricted conjecture remains open here.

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

## Construction of CycleInput

The original [transfer](LihWang/main.lean) still accepts explicit inputs.
The new source derives them from double stochasticity and row support
for 3 ≤ n and r ≤ n. The transfer needs them only for 2 ≤ r and 16r² ≤ n.

| Field | Declaration | Derivation |
|---|---|---|
| quadratic | [cycle_quadratic](LihWang/Spine/Normalise.lean) | The ordered sum in degree two is the sum of squares of X. |
| cubic | [cycle_cubic](LihWang/Spine/Normalise.lean) | Each centered axis contributes a factor of two, giving four times the sum of cubes of X. |
| weighted | [cycle_weighted](LihWang/Spine/Centered.lean) | Contract singleton labels on each axis, retain one repeated pair and bound the remaining factors. |

[Counting](LihWang/Spine/Counting.lean) double-counts permutations to get
coeff(A,k) k! (n)ₖ = per(J) ordered(A,k), with (n)ₖ the falling factorial.
[Moments](LihWang/Spine/Moments.lean) evaluates degrees two and three
by removing the diagonals. Neither calculation divides by per(J).

For the third field [Scaling](LihWang/Spine/Scaling.lean) takes
U = X/(r−1) and z = 2n/r. Then |Uᵢⱼ| ≤ 1 and each absolute row sum is
at most z. [Labels](LihWang/Spine/Labels.lean) uses centering to replace
the sum over unused labels of a singleton by minus the sum over occupied
labels. [Patterns](LihWang/Spine/Patterns.lean) stops once no singletons
remain. For s singletons and b repeated labels, the scalar cost satisfies

    C(0,b) = zᵇ
    C(s+1,b) = s C(s−1,b+1) + b C(s,b).

The first term vanishes at s = 0. [CollisionCost](LihWang/Spine/CollisionCost.lean)
compares C(k,0) directly with the existing derangement recurrence.
[Energy](LihWang/Spine/Energy.lean) retains two entries in one repeated
column, uses 2|uv| ≤ u² + v² and sums the other columns by the absolute
row bound. For R row labels and S column labels this gives
rᴿ zˢ (∑ᵢⱼ Uᵢⱼ²)/(rz). Applying the recurrence on both axes gives the
two weights at r and z. Finally rz = 2n and
(n)ₖ ≥ n(n−1)(n−r+1)ᵏ⁻² for 3 ≤ k ≤ r.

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
