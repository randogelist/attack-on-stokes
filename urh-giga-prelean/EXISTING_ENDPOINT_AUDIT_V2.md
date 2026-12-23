# Existing endpoint audit v2: GIGA residual arithmetic and URH receivers

Branch: main
Mode: PreLean
Target: CX_GIGA_GP -> UNIVERSAL_RH selectedUniversal
Source base inspected: current main; GIGA r5 build receipt remains the only
new compilation receipt specific to the fixed-scalar admission endpoint.

## 1. Strongest exact GIGA arithmetic chain already available

The E01 package already has a coherent chain:

- `gp_fixed_iff`: fixed scalar + fixed rows iff complete norm/table certificate.
- `cx_giga_gp_nativeCertificate`: extract the certificate for the exact
  prescribed scalar.
- `gp_index_only`: convert local norm control and the rounded table into
  `log (residual b κ) / card(s) ≤ Σ_{p in deficit} gpProjection D p`.
- `gpProjection` is explicitly
  `rowDim * m * (r + k) * gpLoose p`.
- `gpLoose_sum`: for every finite prime set S,
  `Σ_{p∈S} gpLoose D p ≤ D.B₀`.
- `gp_table_product`: the rounded table decomposes exactly into the
  projection table plus the index denominator factorization.
- `gp_index_den_eq`: the index denominator reciprocal is definitionally
  identified with `gpIndexScalar D nt`.

Thus the residual estimate immediately simplifies to the explicit uniform
bound

```text
log (residual b κ) / card(s)
  ≤ rowDim * m * (r + k) * B₀.
```

This is a genuine existing theorem route, not a new conjecture. It gives a
uniform upper bound on the residual denominator. It does NOT, by itself,
give a vanishing bound, a negative M_URH score, or a prime-statistic
inequality.

## 2. Most promising existing receiver: selected prime tests

The exact selected-family receiver is already implemented:

- `OddReconstruction` packages the actual global PLSI adapter, resolvent
  decomposition and prime-statistic limit.
- `OddReconstruction.iff_prime` proves
  `zero-line law ↔ PrimeBound`.
- `selected_urh_of_odd_primes` concludes exactly
  `UNIVERSAL_RH selectedUniversal`.

The required inputs are:
- `DownwardProviders selectedFamilies`;
- `OddReconstruction selectedFamilies.grand.nontrivialZero`;
- `OddReconstruction selectedFamilies.motivic.marked.nontrivialZero`;
- the matching Grand prime-statistic identity;
- PrimeBound for both sectors.

The AHVRPNT family reconstruction theorem can supply prime-statistic
limits only when an `AHVRPNTFamilyExtension` is supplied. Importing that
extension as an extra conjectural assumption is disallowed by the CX-only
goal. It must either be constructed from CX_GIGA_GP and standard
mathematics, or replaced by a direct GIGA-derived reconstruction.

## 3. M_URH receiver: reusable but not yet connected

Existing declarations:

- `spec_nonhalt_iff`: SpecNonhalt iff AllPass.
- `all_pass_iff_rows`: AllPass iff the row predicate, under calibration.
- `URH_OF_FINITE_EXISTENCE`: a negative-score witness and sound backend
  yield the receiver target.

The key missing point is not finite-stage logic. It is the absent
translation from a GIGA certificate to the exact provider
`Provider := ℕ → ℕ → ℤ` and its score
`cubicSum h L j k`.

The M_URH backend's `sound` field already assumes the implication from
an admissible negative-score witness to AllPass. No current GIGA endpoint
proves this implication. Also, `CX_GIGA_GP` gives a certificate for every
Data instance, not a negative-score witness in the M_URH coding.

## 4. URHStrong receiver: a second possible route

Existing endpoints:

- `pass_of_certificate`: PartA converts a certificate into Pass.
- `pass_from_late`: PartA + late certificates gives SmallPass.
- `stage02_of_inputs`: realization + small certificates + digit transfer
  gives PartB.
- `stage03_of_exclusion`: row exclusion gives URH.
- `urh_of_inputs`: composes the three stages.

GIGA could plausibly feed `SmallCertificates` only if its residual
denominator bound is converted into the required certificate predicate
for arbitrarily large cutoffs and with the exact `Late` quantifiers.
No such conversion endpoint was found. PartA, Realization, DigitTransfer
and RowExclusion also remain independent obligations.

## 5. Exact bottleneck comparison

The existing GIGA quantity is a nonnegative arithmetic residual:
`log (residual b κ) / card(s)`.

The M_URH quantity is a signed digit sum:
`cubicSum h L j k ≤ k^3`.

The URH prime route instead requires a limiting analytic statistic:
`oddAnchor j * (fullResolvent - primeStatistic) ≤ 1`
frequently in j and X.

There is currently no declared map:
- from `Data Q` and `Wstar Q D` to an M_URH Provider;
- from the GIGA residual to the signed digit sum;
- from the GIGA residual to a PLSI divisor/readout and its prime statistic;
- from the GIGA row family to both selected Grand and motivic objects.

This is the actual attachment bottleneck.

## 6. Shortest next experiment

Before constructing any receiver data, define one candidate arithmetic statistic
from the exact GIGA residual and projection budget, and test whether the
existing inequalities imply one of these exact target shapes:

A. M_URH:
`Pass h L j k`, uniformly for all `j,k`.

B. URHStrong:
`Late (Certificate r.code)`, uniformly for every realized row.

C. Prime receiver:
`PrimeBound D (W.prime i)`, for both Grand and motivic sectors.

The best first test is C if the GIGA projection sum can be identified with
the prime statistic. Otherwise test A. Do not invent a map by defining the
target statistic to equal the desired bound; the statistic must be the
existing one supplied by the selected PLSI/AHVRPNT family.

## 7. Circularity and evidence rules

- The generic `Coverage` or `SelectedReceiverSoundness` equivalence is
  not a derivation.
- `WitnessBackend.sound` is an input field, not a GIGA consequence.
- `finiteWitness_of_admission` is an input field, not a consequence of
  certificate existence.
- Existing selected-family conditional theorems are reusable only with
  their actual coverage and reconstruction inputs.
- r5 compiled the GIGA fixed-scalar endpoint. It did not compile or prove
  this attachment.
- No new bridge is BX-closed. No CX-only URH implication is established.
