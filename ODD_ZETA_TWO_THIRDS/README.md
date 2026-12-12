# ODD_ZETA_TWO_THIRDS

**Work in progress.** The unconditional theorem is open in this package.
The named goal in [main.lean](main.lean) is a proposition. The receiving
theorems have explicit premises. No conjecture is registered as an axiom.

For \(A(N)=\#\{1\le k\le N:\zeta(2k+1)\notin\mathbb Q\}\), the goal with
the proposed witnesses is

\[
 (8\cdot 10^9 A(N))^3\log N\ \geq\ N^2\qquad (N\geq10^{22}).
\]

The final real-power statement has \(c=1/(8\cdot10^9)\). It concerns
irrationality indexed by odd order. This scale alone gives no positive
natural density or transcendence conclusion.

## Proof dependencies

The main entry points are `odd_zeta_two_thirds_of_grids` and `odd_zeta_asymptotic_of_grids`.
The antecedent in both is `GridConstruction oddZeta`. It requires
one grid construction for each admissible index set and dyadic length.
Indices in the deletion set are k, with associated order 2k+1.

| Layer | Source | Role |
| --- | --- | --- |
| [T], [T′] | Root, Scale, Count, Core | Convert the integer-form obstruction to the cubic bound and take real cube roots. |
| [W] | Dyadic, Bounds, Moments, Cert | Choose the length for any common denominator. Use the weighted sum to select a nonzero moment. The rational maximizer is a separate lemma. |
| [I] | Poles, CorrectionSum, Expansion | Deduce integrality of each grouped pole correction, remove deleted orders and obtain the integer form from the supplied expansion. |
| [M], [S] | GridSum, Envelope, BasisPoint | Sum the pointwise envelope by grouping sorted points into blocks and telescoping. |
| [D], [K], [A], [R] | Interpolation, Localization, Kernel, TailPoint, Dominance | Bound the normalized test after the first term. |
| Shared family | GridMoments | Derive the two moment bounds from the same coordinates and array of basis terms. |

## Construction still required

The following obligations are visible in [GridMoments.lean](Spine/GridMoments.lean)
and [Expansion.lean](Spine/Expansion.lean).

1. Instantiate the two integer row families on the actual reduced grids.
   Prove the binomial denominator, shift and size estimates needed by those
   rows. Construct the first surviving point and its translated numerator.
   Grids, Pigeonhole, Joint and Shift contain supporting lemmas.
2. Build the scaled partial fractions, their parity and vanishing rows.
   Derive the primitive-grid zeta identity and the expansion including
   finite corrections. Zeta identifies the Riemann zeta series and ShiftSeries
   handles cancellation at a common cutoff.
3. Construct the sorted points, the interpolation nodes and the basis
   expansion for the common test. Supply the degree, coefficient and
   product bounds and identify the sums of the actual scaled basis terms.

An import checks a module as part of the build. Its lemmas count toward a
proof only when the receiving theorem actually uses them. In particular,
compiling this package alone cannot discharge the construction above.

## Work check

Use the repository's authorized native worker route for the package
`ODD_ZETA_TWO_THIRDS` and target `+main:leanArts`. The pinned toolchain
and sibling NativeMathlib433 dependency are declared in the package.
A work check applies only to its exact source revision.
