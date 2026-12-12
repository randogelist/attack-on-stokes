# Fixed KΘ determinant for ζ(5)

The goal is `Irrational (riemannZeta (5 : ℂ)).re` via the 6n by 6n
pencil with poles n+1 through 8n, numerator D_n^4 after cancellation,
and the signed prime profile of KTheta.Normalization.Profile.L.

**Source candidate.** The top-level implication still has two explicit
premises. No native build result or unconditional formal proof is claimed.
A list of axioms printed by Lean will not report premises bound as theorem
arguments. Check the statement as well as its dependencies.

## Native entry points

- `+KTheta6N.Spine.Finite:leanArts` covers the coefficientwise equivalence
  for an integer lift, the signed multiplier, the large-prime selection
  identities and the integer-polynomial irrationality criterion.
- `+KTheta6N.Spine.Normalized:leanArts` checks the denominator bound
  and the passage from a vanishing normalized value to irrationality.
  At x = a/b, each positive evaluation of an integer polynomial of
  degree at most D gives b P(x)^(1/D) ≥ 1 for b and D positive.
  With the full normalized limit zero, the degree and positivity
  checks need hold only at arbitrarily large indices.
- `+KTheta6N.main:leanArts` includes the signed bound and integer lift,
  the full normalized limit and their irrationality implication.
  The source uses Lean 4.33.0 and the repository-local NativeMathlib433.

## Open formal proofs

| Premise | Required result | Source |
| --- | --- | --- |
| GroupValuations | For 3n < p ≤ 8n, bound the polynomial valuation of the sum of determinant terms with each selected set of pole labels. Both alternating factors and the background row loss enter this bound. | [Classes](KTheta6N/Spine/Classes.lean), [HighAssembly](KTheta6N/Spine/HighAssembly.lean) |
| RealEstimate.ElementaryCap | Prove the elementary real potential is at most −1575483/1000000 on 0 < t < 6. | [RealBound](KTheta6N/Spine/RealBound.lean) |

## Checking the middle band

The [concrete middle bound](KTheta6N/Spine/CheckedMiddle.lean) joins
4,522 half-open intervals covering [1/3,108). The files MiddleBlock00
through MiddleBlock15 supply the rational data. Each row specifies the
floor data, event directions, right endpoint, affine coefficients and
cost. The preceding row determines the left endpoint. The intended Lean
checks use ordinary kernel reduction. The endpoint value, ordering and
cost are checked separately in [CellCheck](KTheta6N/Spine/CellCheck.lean)
and [Rows](KTheta6N/Spine/Rows.lean). [Window](KTheta6N/Spine/Window.lean)
connects accepted intervals to the actual prime sum. The cost is rounded
down per cell to a multiple of 10⁻¹² and sums to −863083247343/500000000000.

## Output and provenance

The [entry module](KTheta6N/main.lean) uses one polynomial sequence for
the integer lift, degree bound 6n, eventual strict positivity, quadratic
logarithmic rate −17881/15000 and normalized limit zero. It retains the
original threshold 466561, cutoff n/108 and six-unit zero-class loss.
The symbols in [KTFamily](KTheta6N/Spine/KTFamily.lean) fix the family.
See [NOTICE](NOTICE.md) for source provenance and attribution. No
external irrationality theorem supplies the conclusion.
