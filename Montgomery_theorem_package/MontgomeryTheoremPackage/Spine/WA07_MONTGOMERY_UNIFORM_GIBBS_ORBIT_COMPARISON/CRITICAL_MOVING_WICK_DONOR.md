# WA07-H — critical moving Wick/correlation donor

Status: B-Tier donor derivation. This is not a new capstone root.

## 1. Zero-side target

The active upper leaf is `CriticalHighShellOffDiagonalLaw` for

  k_h = ceil(4 log(2Yh))

on the Li_84-smoothed dyadic zero shells. After matched multisets are removed, the remaining term is a signed sum over pairs of nonmatching k_h-tuples.

## 2. Prime-side interpretation

Under the explicit-formula transport, the 2k-th shell moment is a centered 2k-point prime correlation. Matched tuple multisets are the Gaussian/Wick contractions. The off-diagonal zero cloud is therefore the spectral image of the non-Wick connected correlation remainder.

Thus a single arithmetic donor can be formulated as:

  MASTER_CRITICAL_MOVING_WICK_CORRELATION

requiring the centered affine/von-Mangoldt correlation remainder to have the Gaussian/Wick upper budget uniformly for every moving system arising from the WA07 shell expansion, through order 2k_h.

## 3. Required moving order

Write the arithmetic scale as x = exp(Y). The smoothed terminal zero height is

  T_Y = exp(Y) Y^4.

Thus on the highest active shells

  k_h = O(Y) = O(log x).

The needed correlation order is therefore genuinely moving:

  order <= C log x.

This is much stronger than a theorem for every fixed order with constants depending arbitrarily on that order.

## 4. Why current Master fixed-system convergence is insufficient

`MovingAffineGapMaster` converts fixed-system convergence into an existential cofinal task budget B(X), but B(X) may grow arbitrarily slowly.

`UniformComplexityWindows` removes the arbitrary Encodable task index and gives genuinely uniform estimates over systems with at most a FIXED number K of forms. However K is fixed before X tends to infinity.

WA07-H needs K=K(X) comparable to log X. Therefore neither existing normal form supplies the required growing-order correlation control.

`PrescribedPolynomialBudget` shows the correct generic rate mechanism: a quantitative rate with controlled dependence on task complexity yields a prescribed moving budget. To feed WA07-H one additionally needs a complexity presentation for the centered 2k-point systems with explicit dependence uniform up to k=O(log X).

## 5. Strongest useful arithmetic donor statement

A suitable donor should avoid arbitrary coding and be parameterized by literal complexity:

  for all sufficiently large X,
  for every 1 <= k <= c log X,
  for every WA07-admissible centered 2k-form system S with coefficient envelope in the registered moving range,
  the signed connected correlation error is at most the Wick/Gaussian budget required by the corresponding shell.

The exact normalization should be inherited from the shell-to-prime transport, not guessed independently.

## 6. Relation to 2026 Gowers results

Current short-interval Gowers uniformity is quantitatively strong but stated for each fixed k. In Teräväinen's 2026 quantitative theorem the saving exponent and implicit constants depend on k. The later 3/5-interval improvement also remains a fixed-order uniformity theorem in its applications.

Hence these results are partial donors for every fixed truncation of the WA07-H ladder, but they do not supply a single estimate uniform to k~log X.

## 7. Donor chain

  MASTER_CRITICAL_MOVING_WICK_CORRELATION
      -> WA07-H CriticalHighShellOffDiagonalLaw
      -> CriticalHighShellMomentLaw
      -> multiscale supremum receiver
      -> WA04
      -> WA01.

This donor is internal to the proof of WA07. It is not promoted to an additional ordinary semantic root.
