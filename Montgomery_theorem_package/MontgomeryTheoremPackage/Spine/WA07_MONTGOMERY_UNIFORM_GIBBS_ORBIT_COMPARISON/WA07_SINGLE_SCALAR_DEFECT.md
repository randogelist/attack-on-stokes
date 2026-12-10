# WA07 — canonical single-scalar defect normal form

Status: B-Tier exact analytical repackaging target.

## 1. Upper scalar

Let

  u(Y) = upperCanonicalDiniRatio(Y) >= 0.

The exact upper WA07 law is

  u(Y) -> 0.

Equivalently, after clipping at one,

  U(n) := sup_(Y>=n) min(1,u(Y)) -> 0.

## 2. Face optimized sparse cost

For one slack r and height H define c(r,H) as the infimum of

  faceSparseChenTotalCost(r,B,Delta)/(faceLogScale(H))^2

over all sparse budgets B and gaps Delta>0 satisfying:

  * every B-supported exact relation is quarter-compatible;
  * every B-supported nonzero zero-linear form has absolute value >= Delta.

If no admissible pair (B,Delta) exists, put c(r,H)=+infinity.

Only the clipped value

  c1(r,H)=min(1,c(r,H))

is used below.

## 3. Face law as a double liminf

The sparse scalar face law says

  for every r0 and epsilon>0,
  there exists r>=r0 such that
  for every H0 there exists H>=H0 with c(r,H)<=epsilon.

Because c is nonnegative, this is exactly

  liminf_(r->infinity) liminf_(H->infinity) c1(r,H) = 0.

Equivalently define

  F(n)
    := inf_(r>=n) liminf_(H->infinity) c1(r,H).

Then

  F(n) -> 0.

## 4. One bounded WA07 defect

Define

  D_WA07(n) := U(n) + F(n).

Then

  0 <= D_WA07(n) <= 2,

and the current sharp sparse-scalar WA07 research content is equivalent to

  D_WA07(n) -> 0.

Thus the ordinary Montgomery architecture can genuinely be written with ONE
scalar research endpoint:

  RH
  + [D_WA07(n) -> 0]
  ---------------------------
  MONTGOMERY_MAXIMAL_PNT,

relative to the theorem-port support already isolated in the package.

## 5. Why this is not a circular score

The upper term u(Y) is computed from the signed centered pair-sum fourth-order
zero statistic BEFORE the pointwise prime-error upper conclusion.

The face term c(r,H) is computed from:

  * finite zero weights;
  * sparse bounded relation compatibility;
  * nonzero linear-form gaps;
  * Chen Fourier approximation and localization entropy.

It does not contain WA02, WA03, a phase-hit witness, or the final prime-error
extremum.

Therefore D_WA07 is an upstream spectral/Diophantine defect, not a renaming of
Montgomery itself.

## 6. Relation with earlier WA07 forms

The chain of exact/stronger presentations is now:

  full Gibbs/orbit comparison                         [historical strongest]
    -> upper/face sector laws
    -> exact pair Dini + cofinal entropy-gap
    -> upper canonical ratio + common Chen gain
    -> upper canonical ratio + coordinatewise weighted cost
    -> upper canonical ratio + sparse weighted cost
    -> D_WA07(n) -> 0                                [single scalar form].

The arrows before the last line include genuine weakenings on the face side;
the last line is an analytical repackaging of the sparse scalar law.

## 7. Formalization note

A literal Lean definition of D_WA07 would require extended-real infimum,
supremum and liminf infrastructure over the finite sparse-budget feasibility
relation. That formal packaging is not required for the existing capstone:

  ACTUAL_MONTGOMERY_FROM_SPARSE_SCALAR_WA07

already proves the same conditional theorem using elementary quantifiers.

For now this file is the canonical mathematical single-scalar normal form;
the quantifier-level Lean source remains preferable for compilation.

## 8. Evidence boundary

No estimate proving D_WA07(n)->0 is claimed. This is an exact organization of
the remaining research content, not evidence promotion.
