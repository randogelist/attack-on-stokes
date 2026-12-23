# O02 PreLean pass 15 — GIGA archimedean scalar is the quadratic anti-invariant prime readout

## Exact source chain recovered

The key E01 source identity is in `GIGAGP_E01/Spine/TightLift.lean`:

    gpJet D - dirCost D
      = Σ_{p ∈ gpPrimes D} 2 * forcedPart D p * log p.

`forcedPart D p` is defined in `New.Curve.LiveSum` as

    Σ_{σ : D.Φ} localAsk D p (nominalWeight D σ) σ.

`New.Columns.SizeEstimates.primeSum_eq_sum_localAsk` gives, for each
place σ and a cutoff U ≥ ceil(x₁),

    primeSum D (nominalWeight D σ) σ
      = Σ_{p<U, p prime} 2 * localAsk D p (nominalWeight D σ) σ * log p.

Summing over σ identifies the same total as `gpJet - dirCost`, up to the
finite cutoff/support convention already fixed by gpPrimes.

`gp_forced_arch` then proves

    exp(rowDim * m * k * (gpJet - dirCost))
      ≤ ‖σ(gpPplus D)‖.

Thus the actual GIGA archimedean scalar is tied to the same quadratic
anti-invariant prime-power statistic used by `primeSum`. This is a more
direct bridge than the previous abstract comparison between gpTableCost
and Dedekind `fieldLambda`.

## Exact character interpretation

`primeSum` uses `lambdaClass d 1 n`, whose source documentation identifies
the coefficient as `Λ(n) * (1 - (n/d))`.
For n=p^e this is

    A_d(p^e) = log(p) * (1 - chiK(d,p)^e).

For the quadratic field K_d, the Dedekind logarithmic Euler coefficient is

    Λ_{K_d}(p^e) = log(p) * (1 + chiK(d,p)^e),

with the same formula at the ramified prime because chiK=0. Hence

    Λ_{K_d}(n) = 2*Λ(n) - A_d(n).

The GIGA primeSum therefore controls the anti-invariant quadratic Euler
component, while the Dedekind row is recovered by combining it with the
ordinary rational von Mangoldt row.

## Quadratic-field O02 route now isolated

For the quadratic base K_d, the remaining analytic bridge can be split
into:

1. Convert the `primeSum`/`gpJet-dirCost` bound into a Riesz upper bound
   for the anti-invariant coefficients A_d(n), with error O(N^a),
   a>1/2, at fourth-power cutoffs.
2. Obtain the matching Riesz estimate for the rational von Mangoldt row
   from the same fixed-scalar CX family (not from an added RH premise).
3. Combine the exact identity Λ_{K_d}=2Λ-A_d to obtain `FieldFourth K_d a`.
4. Reuse `fourth_of_fieldFourth`.

The first step must handle the positive-part cutoff in `primeSum`, the
nominalWeight profile, and the conversion from the scale parameter a to
the Riesz cutoff N. The archimedean identity alone does not perform that
conversion.

## What remains for the requested all-Galois O02

This is a genuine quadratic-character realization, but the O02 receiver
requires every finite Galois K/Q, including nonabelian fields.
For such K, the coefficient is governed by the full permutation
character / Frobenius fixed-point count, not by one quadratic character.
The current GIGA Parameters/Data have one quadratic base character
`chiK(d,·)` and no arbitrary finite Galois group or permutation
representation parameter.

Therefore the current result narrows the analytic problem and identifies
a real GIGA-to-quadratic-Euler-row bridge. It does not yet prove
`GALOIS_DEDEKIND_RH` for arbitrary finite Galois fields.

## Exact next step

Prove the finite partial-summation identity for `primeSum`:

    Σ_{n≤x} A_d(n) * (1 - n/x)

in terms of the family of positive-part sums

    Σ_{n≤a} A_d(n) * (y/n - nominalWeight)^+.

Then insert the GIGA bound for `gpJet - dirCost` and carry the error
uniformly in the fourth-power parameter. This is the next concrete
quadratic subgoal; only after it is complete should the full Frobenius
representation generalization be attempted.

## Evidence

- `New.Curve.LiveSum.localAsk`, `forcedPart`, and `New.Data.AdmissibleData.primeSum` inspected.
- `New.Columns.SizeEstimates.primeSum_eq_sum_localAsk` inspected.
- `GIGAGP_E01/Spine/TightLift.gp_forced_arch` inspected.
- Exact quadratic coefficient identity recorded.
- PrimeSum-to-Riesz partial summation: open.
- Rational zeta companion estimate from CX: open.
- Nonabelian Frobenius generalization: open.
- No Lean build or O02 proof promotion.