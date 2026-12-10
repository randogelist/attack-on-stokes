# WA07-H4 — exact dyadic Dini threshold

Status: B-Tier analytical optimization.

## 1. What the local reproduction receiver really consumes

Suppose a shell at frequency h has local fourth moment M4(Y,h).
Local p=4 reproduction gives schematically

  sup_J |D_h| << [h M4(Y,h)]^(1/4) + O(h^-2).

Therefore the high-zero tail is controlled by the dyadic sum

  Sum_Y = sum_{active h=2^j H} [h M4(Y,h)]^(1/4).

The actual WA04 normalization is

  (log H)^2,

with H=log Y.

Thus the exact sufficient condition is only

  Sum_Y = o((log H)^2).

No absolute summability and no o(1) tail is required.

## 2. Why the old positive log reserve over-solves the problem

The existing flexible law

  M4 << 1/[h log^(4+eta) h]

gives

  [h M4]^(1/4) << log^(-1-eta/4) h,

whose infinite dyadic sum is o(1).

This is much stronger than WA04 asks.

## 3. Clean weaker explicit sufficient law

Take instead

  M4 << 1/[h log^4 h (log log h)^4].

Then

  [h M4]^(1/4)
    << 1/[log h log log h].

For h_j=2^j H and terminal j=O(Y), the integral test gives

  sum_j 1/[(log H+j) log(log H+j)]
    = O(log log Y)
    = O(log H).

Since

  log H = o((log H)^2),

the normalized tail still tends to zero.

This is `CriticalHighShellCenteredPairSumDoubleLogLaw` at the source level
after the Wick/square-mass bridge.

## 4. Borderline interpretation

The true threshold is a Dini-type condition, not a fixed log power.

Writing u=log h and a shell supremum model

  sup |D_h| <= 1/[u L(u)],

the receiver needs

  integral_{log H}^{Y} du/[u L(u)]
    = o((log H)^2).

The choice L(u)=log u is a clean sufficient borderline-scale example.

One can weaken it further by slowly varying factors; for example

  L(u)=log u/(log log u)^(1-delta)

with any fixed delta>0 still gives o((log H)^2).

So even the double-log law is not the abstract semantic minimum; it is the
cleanest explicit source-level weakening currently used.

## 5. Research interpretation

The active upper arithmetic question should therefore not be phrased as
"gain a fixed positive power of log".

The exact requirement is:

  gain enough signed connected-fourth cancellation that the fourth-root
  dyadic shell budget is Dini-small relative to (log H)^2.

This is materially weaker than the historical 4+eta logarithmic reserve.

## 6. Evidence boundary

This document is a receiving-threshold calculation. It proves no new
connected-fourth estimate and no Montgomery theorem.
