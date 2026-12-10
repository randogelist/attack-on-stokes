# WA07-F — correction: logarithmic Kronecker cutoff is the minimal quantitative donor

Status: B-Tier correction.

## 1. Quantitative Kronecker coefficient range

The localized Turan/Gonek--Montgomery quantitative Kronecker theorem does not
accept an arbitrary slowly growing dual cutoff.

For N frequencies and phase tolerance eta, the theorem tests nonzero integer
relations with coefficient bound of size

  M(N,eta) ~ eta^(-1) log(N/eta).

This is exactly the source definition

  faceKroneckerCoefficientBudget eta T.

Therefore an assumption controlling only some unspecified unbounded cutoff
Q(T)->infinity is not sufficient unless Q(T) is also proved to dominate
M(N(T),eta) for the phase tolerance used by the receiver.

## 2. Canonical face donor

The minimal current face donor is therefore

  CanonicalFaceKroneckerLogarithmicLI.

For every fixed slack r and fixed eta in (0,1/2), it assumes the small-divisor
bound only for

  |k_gamma| <= ceil(eta^(-1) log((N(T)+2)/eta)).

This is logarithmic in the zero-coordinate count for fixed eta.

## 3. Relation to stronger donors

The valid hierarchy is

  CanonicalEffectiveLI
    -> CanonicalFaceFiniteScaleLI
    -> CanonicalFaceSlackFiniteScaleLI
    -> CanonicalFaceKroneckerLogarithmicLI

after the classical theorem-port comparison

  logarithmic Kronecker budget <= sqrt(N(T)).

The previously prepared `CanonicalFaceEntropyLimitedLI` is retained only as a
diagnostic abstraction. By itself it is too weak to invoke the quantitative
Kronecker theorem and is not an active donor.

## 4. Consequence

The intended face chain is

  CanonicalFaceKroneckerLogarithmicLI
    -> quantitative localized Kronecker theorem
    -> positive-face phase hit
    -> WA05
    -> WA02
    -> cubic sign transfer
    -> WA03.

## 5. Cross-sector benefit

The same logarithmic small-divisor law contains coefficients 2 eventually, so
it also rules out non-Wick exact pair-sum collisions in the upper H4 packet.

Thus it supplies pair-sum rigidity theoremically, leaving only NONZERO
pair-sum mixing as the upper research term.

## 6. Evidence boundary

This correction weakens no theorem claim and proves no new small-divisor
estimate. It only fixes which prepared face condition is sufficient for the
published quantitative Kronecker receiver.
