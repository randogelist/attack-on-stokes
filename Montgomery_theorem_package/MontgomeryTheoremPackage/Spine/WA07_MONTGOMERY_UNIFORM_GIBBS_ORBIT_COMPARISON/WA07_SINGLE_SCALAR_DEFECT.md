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

For one slack r and height H define c(r,H) as the infimum of TWO admissible
sparse mechanisms, normalized by (faceLogScale H)^2.

GM branch:

  faceGMSparseTotalCost(r,B,Delta),

over sparse budgets with

  * no nonzero B-supported exact relation;
  * every nonzero B-supported linear form has absolute value >= Delta;
  * 2*pi <= Y_face(r,H)*Delta.

Compatible-Chen branch:

  faceSparseChenTotalCost(r,B,Delta),

over sparse budgets with

  * every B-supported exact relation quarter-compatible;
  * every B-supported nonzero form has absolute value >= Delta.

Thus c(r,H) is the infimum over the union of both witness classes.  Put
c(r,H)=+infinity only if neither mechanism has admissible data.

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

The face term c(r,H) is computed from finite zero weights and finite
linear-form data, optimizing between:

  * bounded independence with the dimension-free localized weighted
    Gonek--Montgomery cost; and
  * target-compatible exact dependencies with the Chen reconstruction cost.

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
    -> upper canonical ratio + hybrid sparse cost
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


## 9. Dimension-free independent branch

Gonek--Montgomery Theorem 5.1 gives, whenever the selected bounded mode box has
positive nonzero-form gap delta,

  sum w_n ||lambda_n t-alpha_n||^2
    <= (pi^2/16) sum w_n/M_n^2
       + (1/(2 T delta)) sum w_n

inside any interval of length T>=1/delta.

Hence exact bounded independence of a retained sparse subset removes the
Cartesian entropy factor completely.  The hybrid definition of c(r,H) makes
this published route available whenever it is cheaper, while retaining the
compatible-dependency Chen fallback at other heights.

This hybridized c(r,H) is the face component used by the sharpest current
single-scalar defect D_WA07.


## 10. Literal witnessed scalar source

The abstract clipped-sup/liminf presentation above now has an exact
quantifier-level source replacement:

  WA07WitnessedSingleScalarLaw.

A witness carries one nonnegative scalar sequence d(n) with d(n)->0.

For each n:

  UPPER:
    one threshold Y_n such that every Y>=Y_n satisfies
      upperCanonicalDiniRatio(Y) <= d(n);

  FACE:
    one fixed slack r_n>=n and a cofinal height family
      H_n(H0)>=H0
    such that at every selected height the hybrid sparse face mechanism
    (GM-independent or Chen-compatible) has normalized cost <= d(n).

The cofinal height family is essential.  A previous one-height-per-index draft
would not recover the face quantifier because the slack must remain fixed while
H0 varies; that draft has been corrected.

Prepared source proves

  WA07WitnessedSingleScalarLaw
  <->
  CriticalHighShellCanonicalDiniRatioLaw
  AND
  CanonicalFaceCoreSparseHybridScalarLaw.

The reverse implication uses the explicit diagonal precision

  d(n)=1/(n+1),

choosing one upper threshold and, for the face side, one fixed slack together
with a cofinal family of hybrid witnesses.

The actual-zeta conditional capstone is

  ACTUAL_MONTGOMERY_FROM_WITNESSED_SINGLE_SCALAR_LAW.

Hence the single-scalar normal form is now available without EReal supremum,
infimum or liminf infrastructure.

Evidence status remains PREPARED_SOURCE_ONLY / UNCOMPILED.
