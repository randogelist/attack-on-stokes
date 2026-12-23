# PreLean pass 9 — moving-scale GIGA versus finite Laguerre cutoff

## New useful reduction: the finite prime range can be covered

The finite Laguerre statistic at index k uses

    primeCutoff(k) = floor(exp(4*k)).

The GIGA E01 prime set is

    gpPrimes(D) = {p prime : p < ceil(D.x₁)}.

`CX_GIGA_GP Wstar` quantifies over every admissible `(Q,D)`, not one fixed
scale. The compact source endpoint `Data.exists_data` (in
`New.Data.AdmissibleData`) constructs admissible data at arbitrarily large
scale and in particular supplies

    log D.x₁ = x^(ε/6)

for sufficiently large x, for fixed admissible P and 0 < ε < 1/100.

Thus, for each fixed k, choose x large enough that x^(ε/6) ≥ 4k.
Then D.x₁ ≥ exp(4k), so every prime in the finite Laguerre cutoff lies
inside the GIGA prime range. This removes the immediate support/range
obstruction.

## What the scale reduction does not give

The automorphic statistic `finitePrimeLaguerre A D_A k` is attached to one
fixed automorphic datum D_A and its fixed von Mangoldt coefficients.
The GIGA certificate at scale k is attached to a possibly different
`Data D_k` and the prescribed scalar `Wstar Q_k D_k`.

Consequently, coverage of the prime range does not identify the weights.
We still need a scale-compatible readout theorem showing that the GIGA
prime table at D_k produces the same automorphic coefficients, or a
uniformly controlled transform of them, independently of k.

In particular, do not infer coefficient equality merely from
`p ≤ D_k.x₁`. The GIGA exponent table κ records rounded local norm costs;
it is not definitionally the von Mangoldt coefficient
`A.vonMangoldt D_A p`.

## Exact decomposition of the remaining bridge

For every automorphic datum D_A and cutoff k, construct an admissible
GIGA datum D_k and prove three separate statements:

1. **Range:** `primeCutoff k ≤ ceil(D_k.x₁)`. This is supplied by
   `exists_data` and the universal quantifier in CX_GIGA_GP.
2. **Coefficient/readout:** the exact GIGA prime weights, including
   multiplicities and normalization, reproduce or dominate
   `A.vonMangoldt D_A n / n^3` in the Laguerre sum for every
   `2 ≤ n ≤ primeCutoff k`.
3. **Pole/scale remainder:** the same construction controls
   `poleTaylorCoefficient A D_A k` and any scale-dependent error by
   `C_b * b^k`, with constants independent of k.

Only (2) and (3) remain genuinely arithmetic/analytic. The finite range
condition (1) is no longer an independent WX obligation.

## Exact existing receiver chain

`finiteArithmeticBound_iff_weightedL1` identifies the desired bound with
absolute summability of the weighted finite-Laguerre coefficients.
`hvrTransfer_iff_weightedL1` identifies that with the HVR transfer form,
but the registered HVR endpoint is an independent A-Tierable input and
must not be imported as a substitute for CX_GIGA_GP in this target.

`GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL` then consumes the finite arithmetic
bound together with exact automorphic coverage and forward analytic
conditions. `GrandDirect.universal_of_grand` is the reusable URH receiver.

## Recommended next proof experiment

Do not yet add another generic supplier field. First derive a concrete
scale-compatible coefficient identity for one actual automorphic datum:

    A.vonMangoldt D_A n / n^3
      = GIGAReadout(Q_k, D_k, n)

or a two-sided estimate with an explicit summable error, for every
`2 ≤ n ≤ primeCutoff k`.

Then derive the pole Taylor estimate from the same scalar readout.
If the actual GIGA scalar `Wstar Q_k D_k` changes with k in a way that
cannot preserve these coefficients, this direct finite-Laguerre route
will need a different fixed-scalar encoding.

## Status

- Finite cutoff support coverage: reduced using `exists_data`.
- GIGA coefficient to automorphic von Mangoldt identification: WX.
- Pole Taylor/scale remainder estimate: WX.
- HVR transfer route: existing receiver only; registered HVR premise
  not allowed as a replacement for CX_GIGA_GP.
- Exact automorphic coverage and forward analytic conditions: remain
  explicit construction obligations.
- No new Lean build; no endpoint promoted to BX.
- No CX-only URH implication established.