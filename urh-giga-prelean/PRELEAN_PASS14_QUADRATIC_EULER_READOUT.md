# O02 PreLean pass 14 — exact quadratic-character readout

Target remains: `CX_GIGA_GP Wstar -> GALOIS_DEDEKIND_RH` for every finite
Galois number field, with no additional RH-bearing premise.

## 1. Exact source-level prime statistic

`New.Curve.LiveSum.localAsk` is defined by

    (1 - chiK(d,p))/2
      * Σ_{e≥1, e odd or p=d}
          (y/p^e - nominalWeight(place(-p^e)*σ))⁺.

`New.Data.AdmissibleData.primeSum` is defined by

    Σ_{1≤ν≤a} lambdaClass(d,1,ν)
      * (y/ν - nominalWeight(place(-ν)*σ))⁺,

where `lambdaClass` is the quadratic-character von-Mangoldt weight.

The exact source theorem `primeSum_eq_sum_localAsk` rewrites this as

    primeSum(y,σ) = Σ_{p<U, p prime} 2*localAsk(p,y,σ)*log p.

The proof explicitly unfolds the von Mangoldt prime-power support and
uses `chiK_cases` and `vonMangoldt_apply_pow`. This is not a generic
prime-window assertion: it is an exact quadratic-character prime-power
readout.

## 2. Exact quadratic Euler-row interpretation

For an unramified rational prime p and its quadratic character χ_d, the
Dedekind logarithmic Euler coefficient at n=p^e is

    Λ_d(p^e) = log(p) * (1 + χ_d(p)^e),

while the GIGA anti-invariant character coefficient is

    A_d(p^e) = log(p) * (1 - χ_d(p)^e).

At ramified p=d, χ_d(p)=0 and the same two expressions both give
`log p` at every positive power.

Therefore the exact coefficient identity is

    Λ_d(n) = 2*Λ(n) - A_d(n),

where `A_d(n)=Λ(n)*(1-χ_d(n))` and `Λ(n)` is the ordinary von Mangoldt
function. Equivalently, the GIGA character statistic is the anti-invariant
quadratic component; the Dedekind row is the complementary invariant
component plus the rational zeta row.

This identifies the correct bridge object for the quadratic base field.
It does not yet identify the GIGA `primeSum` with a Riesz sum: `primeSum`
contains the positive-part cutoff against `nominalWeight`, so one must
still prove the corresponding explicit-formula / partial-summation
comparison with the full coefficient sequence `A_d(n)`.

## 3. Exact GIGA table decomposition is compatible with this local split

The E01 source gives

    gpIndexPower(nt,p) = nt * floor(allowedLoss(p)*dim(Column)),
    gpIndexSet = {N} ∪ nonsplitPrimes,
    gpTableCost = 2*gpIndex + gpProjection.

`allowedLoss(p)` is supported on nonsplit primes p<x₁ and the distinguished
prime N. The source `gp_table_product` proves

    κ = ρ + (B^n).factorization,
    C(κ) = B^n * C(ρ),

and `gp_index_den_eq` identifies the index denominator reciprocal with
`gpIndexScalar`.

Thus the denominator/index part is concentrated on the same quadratic
nonsplit prime set that supports the anti-invariant character readout.
The projection table is a separate nonnegative local-cost component.
This is a genuine structural match of supports, but not yet equality of
exponents with the Dedekind Euler coefficients: `allowedLoss` contains
`3*loss(p)` and the finite-dimensional column factor, not the fixed
coefficient `1-χ_d(p)^e`.

## 4. What this can potentially close

At the quadratic base field K_d, the target row is

    fieldLambda(K_d,n) = 2*Λ(n) - A_d(n).

A route to `FieldFourth K_d a` is therefore:

1. derive the required Riesz lower bound for the rational von Mangoldt row
   `Λ(n)` from the same fixed-scalar CX family;
2. derive a matching Riesz upper bound for the anti-invariant row `A_d(n)`
   from `primeSum_eq_sum_localAsk` and the GIGA budget;
3. combine them using the exact coefficient identity;
4. use `fourth_of_fieldFourth` and the existing O02 receiver.

Steps 1 and 2 require explicit error terms of order `N^a`, `a>1/2`, with
the correct sign. The existing primeSum upper budget is not automatically
the needed Riesz upper bound; the positive-part cutoff and nominalWeight
must be removed with a proved summation identity.

## 5. The nonabelian O02 boundary remains

`GIGA Parameters` carries one quadratic character `chiK(d,·)` and the
associated quadratic CM field. The primeSum identity above therefore
controls one one-dimensional quadratic character component.

For a general finite Galois extension K/Q, the Dedekind Euler coefficient
is governed by the fixed-point count of Frobenius in the permutation
action on embeddings/cosets. It is not determined by one quadratic
character. In particular, for a group with no quotient of order two,
there is no nontrivial quadratic character that can encode its identity
Frobenius class.

Consequently this quadratic readout does not yet imply `FieldFourth K a`
for arbitrary nonabelian K. The common-compositum tower does not repair
this: adjoining the GIGA quadratic field only records the Frobenius
restriction to that quadratic subfield, not the full Frobenius element
in the nonabelian factor.

To close the requested O02, one still needs either:
- a GIGA generalization whose arithmetic data carry the full permutation
  character / Frobenius action for each finite Galois K; or
- a proved theorem reconstructing the full Dedekind Euler row of K from
  the available quadratic-character family, with the exact coefficient
  and error bounds. No such theorem was found in the inspected sources.

## 6. Next concrete derivation

First isolate the quadratic case. Prove a finite identity converting
`primeSum_eq_sum_localAsk` into a truncated weighted sum of `A_d(n)`;
then prove the summation-by-parts estimate that transfers the GIGA budget
to its fourth-power Riesz mean. This tests the strongest actual arithmetic
content of the existing GIGA interface without pretending it already
handles nonabelian Frobenius classes.

Only after that succeeds should the construction be generalized from
`1-χ_d(Frob^e)` to the required full permutation-character statistic.

## Evidence

- `LiveSum.lean`, `SizeEstimates.lean`, `AdmissibleData.lean`,
  `GIGAGP_E01/Spine/{Shared,Index,CompactRows}.lean` source-inspected.
- `primeSum_eq_sum_localAsk`, `gp_table_product`, and
  `gp_index_den_eq` are existing source endpoints.
- Quadratic coefficient identity derived from the standard Euler factors.
- PrimeSum-to-Riesz transfer remains open; nonabelian extension remains open.
- No new Lean build, worker result, or O02 proof promotion.
- No RH or GRH premise added.