# WA07-H — logarithmic threshold for sign-free pair complexity

Status: B-Tier analytical optimization.

## 1. Inputs

Let

  C_pair(Y,h)
    = collision multiplicity + absolute off-diagonal Schur row

for one active canonical fourth-wavelet shell.

Assume the finite algebra bound

  max(0,E_pair(Y,h))
    <= C_pair(Y,h) V_h^2,

where the classical multiplicity-aware square-mass layer gives

  V_h <= C0 log^2(2h)/h.

## 2. Exact fixed-log threshold

Suppose for some eta>0

  C_pair(Y,h)
    <= C1 h/log^(8+eta)(2h).

Then

  h max(0,E_pair)
    <= C h * [h/log^(8+eta) h] * [log^4 h/h^2]
    = C/log^(4+eta) h.

Taking the fourth root gives the canonical shell Dini cost

  c(Y,h)
    <= C' / log^(1+eta/4)(2h).

On the dyadic grid h_j=2^j H, put u_j=log(2h_j).  Consecutive u_j
differ by log 2, so

  sum_j u_j^(-1-eta/4)

is bounded by the tail of a convergent p-series/integral:

  O_eta((log H)^(-eta/4)).

In particular it is

  o((log H)^2),

which is exactly the upper Dini requirement.

Hence

  PairComplexityControlsCenteredEnergy
  + CriticalHighShellSquareMassLaw
  + CriticalHighShellPairComplexityLogSaving
  -> CriticalHighShellExactPairDiniLaw.

## 3. Why exponent eight is the borderline

If only

  C_pair << h/log^8 h,

then the shell cost is merely

  c(Y,h) << 1/log h.

The dyadic sum up to the terminal shell is comparable to

  integral_(log H)^Y du/u
    ~ log Y,

whereas the allowed Montgomery normalization is only

  (log H)^2

with H=log Y. Since log Y=H is much larger than (log H)^2, exponent
eight without an additional slowly varying gain is not enough.

Thus a fixed log-power criterion needs strictly more than eight powers.

The exact borderline can instead be expressed by a Dini factor L:

  C_pair(Y,h)
    <= h/[log^8 h * L(log h)^4],

provided

  integral_(log H)^Y du/[u L(u)]
    = o((log H)^2).

This is the sign-free analogue of the exact semantic Dini threshold.

## 4. Comparison with the earlier power donor

The old sufficient condition

  C_pair << h^(1-delta)

is vastly stronger than necessary.

For every fixed delta>0 it implies the logarithmic condition for every fixed
log exponent, but the converse is false.

The new clean structured threshold

  C_pair << h/log^(8+eta) h

therefore identifies the real size of the gap in the sign-free approach.

## 5. Relation to current literature

Classical zero counting gives only schematic

  C_pair <= h * polylog h

for an absolute Schur treatment.

Thus the missing improvement is logarithmic rather than polynomial in h.
This agrees with the Gafni--Tao calibration: their unsigned fourth-energy
technology reaches the correct polynomial scale but loses positive powers of
logarithm when the center phase and Wick subtraction are discarded.

Global additive energy still does not imply the needed UNIFORM row/fibre
log-saving.

## 6. Consequence for research priority

The sign-free upper problem should no longer be phrased as seeking a power
saving in pair-sum crowding.  A much more realistic structured target is:

  gain just over eight logarithmic powers in the combined exact-collision
  and absolute off-diagonal pair complexity.

Even this remains stronger than the semantic signed Dini law, where
oscillatory cancellation can replace absolute crowding estimates.

## 7. Evidence boundary

This is a receiver-scale derivation. It proves no logarithmic pair-complexity
saving for actual zeta zeros and no Montgomery theorem. The corresponding
Lean proposition is prepared source only.
