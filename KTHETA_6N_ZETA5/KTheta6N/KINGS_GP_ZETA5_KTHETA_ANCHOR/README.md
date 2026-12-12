# KΘ anchor for ζ(5)

These modules formalize selected implications from the BX index in
KINGS_GP_ZETA5_KTHETA_ANCHOR_B-TIER. The hypotheses appear in each theorem.
The package is KTHETA_6N_ZETA5. The target is
`+KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.main:leanArts`.
The original package entry point, normalization and dependencies are unchanged.

## Interfaces

| Source | Statement or dependency |
| --- | --- |
| Spine/Anchor | BX01 minimum over all integer numerators, finite mediant construction and BX32 equivalence between a uniform cofinal margin and rational tests for shrinking enclosures. |
| Spine/Farey | BX01 unimodular composition, error and Gram transport, homogeneous substitution, floor test, score window and H3 → P3. |
| Spine/TwoDirections | BX26 two-row minor bounds, quadratic slopes and rational enclosures from coefficient and smallness estimates. |
| Spine/Schedule | BX32 least even order using integer powers, cofinality, cap-squared error bound and rational zeros. |
| Spine/Rank | BX28 individual rank, sign, inverse and spacing limits from exterior product asymptotics, Gram ratios and spectral data. |
| Spine/Parity | BX29 fixed increments, uniform even inclusion and strict decrease of intersections from the two edge limits. |
| Spine/Separation | BX02, BX18, BX24, BX30 arithmetic implications from integral polynomial, decay, factorization and variation bounds. Uses KTheta6N.integer_scaled_eval₂. |
| Spine/Transport | BX31 rational interpolation, expansion of supplied endpoint factors for the existing KTheta.Family.pencil and the two-block evaluation identity. |
| Spine/Signed | BX25 signs of Taylor coefficients and individual ranks from minor signs, expansion and dominant products. |
| Spine/Oscillation | BX27 weak limit mass bound and equality criterion under isometry, weak convergence and pairing decay. |
| Spine/Diagonal | BX32 positive rational diagonal factorization for the two affine entries, scheduled nesting under BX29. |
| Spine/Successor | BX02 and BX30 positivity for all larger caps satisfying the power bound and the stated Apéry zero-slope exclusion. |
| Spine/Window and Spine/CapWindow | BX02 reduction from positive jumps of length at least two to a two-step subinterval. At the two rates the window uses powers 440 and 278. |
| Spine/Entries | BX03 to BX04 with the two original pole sums, assuming the slope and moment bounds. Derives the scaled approximation and residue criterion on the original ceiling schedule. |
| Spine/Minimizers | BX14 existence of exact least-denominator minimizers, including zero residues, and distinctness on denominator drops. |
| Analytic | rank_to_scheduled. |
| main | rank_to_jump, zeta5_separation, zeta5_anchor, zeta5_tests, zeta5_selected and zeta5_schedules. |

## Proof boundary

The score is an infimum over integer errors. H3 uses the equivalent cofinal
fixed-threshold formulation. WX01 would establish the threshold for ζ(5).
Here H3 is an antecedent or one side of an equivalence.

The file set does not derive the exterior product limit, the signed prime
content, the sharp equilibrium bounds, the actual eventual Gram estimates
or existence of rational endpoint factors from interval nesting. These
are dependencies of stronger specializations. No full proof of ζ(5)
irrationality or completion of all 32 BX endpoints is claimed. The exact
theorem arguments govern each implication. A native work check, if successful,
covers only the exact submitted source and target.

## Additional arithmetic target

A separately buildable arithmetic target is
`+KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Additional:leanArts`.
It imports the shared Anchor, Farey and Separation modules and adds the
following implications.

* BX04 and BX05 cover the cap-squared Lipschitz estimate, rational clearing
  of the fixed threshold, and the comparison of cut signs from a separation bound.
* BX06 and BX08 give cofinal escape above one quarter, the two-anchor
  alternative and a sufficient criterion for P3 at anchor three. Active.Data
  takes the continued-fraction recurrences, tail identities and band formula.
* BX14 gives the fixed-lag determinant criterion for accurate minimizing
  pairs. Selection derives eventual denominator monotonicity from scaled
  approximation accuracy, minimization, and distinct fractions at a drop.

The analytic target is
`+KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Analytic:leanArts`.
The integrated main imports both and the two-step window. Its zeta5_tests
uses the actual numerator and denominator of the lower scheduled rational
zero. Given the two line bounds and minimizers with distinct fractions
on denominator drops, the diagonal, residue, and lag criteria are
equivalent and imply a cofinal one-step transition. The theorem
zeta5_selected constructs the needed minimizers by two least-element
arguments. The theorem zeta5_schedules links the original two entries
and the later diagonal certificates through the same score. Their
occurrence at the prescribed anchor remains WX01.

For a fixed estimator exponent d, Successor.transfer gives jumps to all
C ≥ B^d + B and excludes |Lx − p| ≤ B/(2P) when 1 ≤ L ≤ B and P ≥ B^(d+1).
CapWindow.windows gives an internal two-step transition whenever k ≥ 2
and 4^k ≥ 1 + B^(d−1), for all late starting caps. The fixed profile and
the original rate have separate receiving theorems. Neither estimate
alone establishes the one-step margin.
