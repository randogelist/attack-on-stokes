# WA07-H — truncated-variance semantic boundary

Status: B-Tier classification correction.

## 1. Exact receiver threshold

`CriticalHighShellTruncatedVarianceDiniLaw` is the weakest prepared upper
condition currently connected directly to WA04.

For each active shell it permits a threshold lambda and a large-value L2
budget e satisfying

  average[ |D_h|^2 1_(|D_h|>lambda) ] <= e^2/h,

and globally only

  sum_active (lambda+e) = o((log H)^2).

Via local bandlimited reproduction this is exactly the scale consumed by the
Montgomery upper boundary.

## 2. Why it is not the preferred arithmetic research donor

For a purely semantic comparison, take

  lambda(Y,j) >= sup_local |D_h|,
  e(Y,j)=0.

Then the large-value energy is identically zero. The only remaining condition
is precisely a Dini-small bound on the shell suprema.

So truncated-variance Dini is very close to the high-zero upper conclusion
itself. It is an excellent exact receiver threshold, but it does not explain
where arithmetic cancellation comes from.

## 3. Upstream non-circular donor

The preferred research normal form remains the signed centered pair-sum Dini
law

  CriticalHighShellCenteredPairSumDiniLaw.

It controls the fourth-order spectral/prime correlation before pointwise
shell suprema are known and therefore isolates a genuine arithmetic/spectral
cancellation statement.

The deterministic chain is

  centered pair-sum Dini
    + square-mass/Wick support
    -> fourth-moment Dini
    -> truncated-variance Dini
    -> local reproduction
    -> WA04.

Thus:

  semantic minimum: truncated-variance Dini;
  preferred research donor: centered pair-sum Dini.

## 4. Capstone interpretation

`ACTUAL_MONTGOMERY_FROM_TRUNCATED_DIAGONAL_WA07` has the weakest prepared
research payload syntactically, but its upper field should be read as an exact
analytic threshold rather than a new independent arithmetic conjecture.

`ACTUAL_MONTGOMERY_FROM_DINI_DIAGONAL_WA07` is the sharper research-architecture
capstone because its upper field remains upstream of the pointwise receiver.

## 5. Evidence boundary

This is a dependency classification. No upper estimate, WA07 closure, or
Montgomery theorem is proved.
