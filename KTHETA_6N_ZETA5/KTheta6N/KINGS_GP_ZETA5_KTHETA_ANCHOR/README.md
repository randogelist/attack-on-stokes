# KΘ anchor for ζ(5)

These are Lean source candidates for the first BX batch of
KINGS_GP_ZETA5_KTHETA_ANCHOR_B-TIER, sections 2, 3, 18, 24 and 26–32.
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
| main | rank_to_jump, zeta5_separation and zeta5_anchor. |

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

The second independent target is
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

The two work targets have different import closures. Neither includes a
proof of WX01. Formalization of the remaining analytic endpoints is pending.
