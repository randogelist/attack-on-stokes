# WX06 numbered supplication assembly

Branch: main. Target: WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.
Classification: prepared B-Tier / uncompiled.

| Directory | Source | Exact role | State |
|---|---|---|---|
| supplication_01 | AlphabetGrowth_uncompiled.lean | Actual alphabet growth, using native clipping and denominator power bounds | Proof body prepared |
| supplication_02 | GridSmall_uncompiled.lean | Actual gridBound tends to zero in its Archimedean sense, including ε = ∞ | Proof body prepared |
| supplication_03 | BlockPolynomial_uncompiled.lean | Literal scaled grid, cardinality, block readout, invariance, and local nonzero polynomial of degree ≤ dD | Helpers prepared; polynomial construction OPEN |
| supplication_04 | FiniteGridBound_uncompiled.lean | Sharp dependent-grid Schwartz–Zippel and exact bad-fraction bound | Proof bodies prepared |
| supplication_05 | ProductTransfer_uncompiled.lean | Exact resampling identity and quantitative global measure bound | Identity OPEN; receiver proof body prepared |
| main-endpoints | Endpoint_uncompiled.lean | Construct the unchanged WX06 record and expose downstream scalar-nullity | Conditional assembly prepared |

The public assembly has exactly two unresolved local inputs:

1. WX06BlockPolynomial P ν: after RankBlock, construct a nonzero real
   polynomial for almost every complement, with exact finite-grid zero
   equivalence and total degree at most d * polyDegree Q.
2. WX06BlockResampling P ν: prove scalarBad measurability and the exact
   probability identity averaging the finite-block bad fraction over the
   actual code law. This identity does not take RankBlock or any polynomial
   or degree bound as a premise.

The first input uses the exact WX04 measure carrier, digit-series majorants,
affine numerator/denominator and the covariance derivative from WX05.
A nonzero Jacobian at a positive-mass witness gives an open image. Prove
that the known nonzero Q cannot vanish on that image, then clear denominators.
Schwartz–Zippel can be applied to the already nonzero Q to prove the open-box
identity, or use univariate root finiteness and induction. Never apply
Schwartz–Zippel to the denominator-cleared polynomial before proving it
nonzero. For d=0 the nonzero constant gives an empty bad set.

The second input uses Measure.infinitePi_pi, eq_infinitePi,
infinitePi_map_piCongrLeft, infinitePi_eq_pi, and Measure.prod_apply.
Reindex into the selected block and complement; prove the product law by
finite-cylinder uniqueness, identifying each selected coordinate with its
actual scaled digit grid. The exact replacement congruence proves the
conditional fraction is independent of the old selected coordinates.
Continuity or measurability of scalarBad follows from the actual uniform
digit-series bound and WX04 probability/support/positive mass.

The native source already provides denom_sq_le_twice_ratio. Consequently
supplication_01 uses q² ≤ 2r, w ≤ 2q^θ, and eventual
4m ≤ q^(2-θ) to obtain m*w ≤ r, then natural division. The zero-variable,
zero-degree, and empty-product cases are not removed from the existing
WX06 contract.

## Integration boundary

Input_uncompiled.lean is the frozen contract/receiver. The main-endpoints
facade imports it and the numbered proof modules. The existing direct
conditional parent chain is kept minimal and unchanged. Once the two
open local obligations have proof providers, the parent can import the
facade and supply the constructed WX06 record instead of an independent
WX06 premise. The current source does not claim that provider exists.

The exact native dependency foundation remains Lean 4.33.0 / Mathlib
db584cd6d46c92f209a44c0f1c829460d327499d. Provider pin unchanged:
286f544daf68c3dbb0aba5f3493f105d92157d78 (NOTE-0051).
No Lean/Lake/kernel execution, worker request, explicit hashing,
provider adoption, or evidence promotion.
