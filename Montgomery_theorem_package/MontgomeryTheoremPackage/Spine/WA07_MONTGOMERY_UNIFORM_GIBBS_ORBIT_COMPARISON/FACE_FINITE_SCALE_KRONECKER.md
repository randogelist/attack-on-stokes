# WA07-F — finite-scale Kronecker face donor

Status: B-Tier analytical reduction. No unconditional small-divisor theorem is claimed.

## 1. Why full ELI is stronger than the face receiver needs

For height T let N(T) be the number of distinct critical-line zero coordinates.
The canonical Fejer face has total mass ~ (log T)^2 and needs only a phase
defect o((log T)^2). It is enough to place every active phase within a
slowly shrinking angle delta_T -> 0 of the target -pi/2.

Take for example

  delta_T = (1+N(T))^(-1/4).

Then the weighted defect is O(delta_T^2) times the total mass, hence o((log T)^2)
once N(T)->infinity.

To build such a phase box by a trigonometric/Fourier approximation, a
coordinate Fourier cutoff of order delta_T^(-1)=O(N(T)^(1/4)) is sufficient.
The source donor uses the safely larger budget

  Q(T)=floor(sqrt(N(T))).

This is far below Lamzouri's full coefficient budget N(T).

## 2. Slack-indexed small-divisor exponent

For face slack r the available time scale is

  log Y = T^(1+1/(r+1)).

The source chooses

  epsilon_r = 1/[2(r+2)],

which satisfies

  1+epsilon_r < 1+1/(r+1).

The proposed small-divisor input is only

  |sum k_gamma gamma|
    >= C_r exp(-T^(1+epsilon_r))

for nonzero integer vectors with

  |k_gamma| <= sqrt(N(T)).

This is `CanonicalFaceSlackFiniteScaleLI`.

## 3. Entropy budget

A box-localizer with coordinate cutoff Q has at most roughly

  (2Q+1)^N

Fourier modes. Its logarithmic mode count is

  N log(2Q+1) = O(N log N).

Classical Riemann--von Mangoldt counting gives

  N(T)=O(T log T),

so

  N log N = O(T (log T)^2).

For every fixed slack r this is

  o(T^(1+1/(r+1))).

Likewise the reciprocal small-divisor cost contributes

  T^(1+epsilon_r)

to the logarithm of the required time horizon, and

  T^(1+epsilon_r)
    = o(T^(1+1/(r+1))).

Therefore the critical face time budget has room for both the Fourier entropy
and the finite-scale small-divisor loss.

## 4. Intended effective-Kronecker bridge

A quantitative torus-box argument should give

  CanonicalFaceSlackFiniteScaleLI
  + classical N(T)=O(T log T)
  -> actual t in [Y-1,2Y+1]
     with phase defect <= epsilon (log T)^2.

This is the source target

  SlackFiniteScaleLIToPositiveFaceRecurrence.

Unlike the older `EffectiveLIToFaceMGF` route, it does not ask for a complete
independent-model moment-generating-function comparison. It asks only for the
single phase hit consumed downstream.

## 5. Relation to Lamzouri ELI

The source proves the implication chain

  CanonicalEffectiveLI
    -> CanonicalFaceFiniteScaleLI
    -> CanonicalFaceSlackFiniteScaleLI.

So Lamzouri ELI remains a valid stronger donor. But the new endpoint isolates
a strictly smaller Diophantine requirement tailored to WA07.

## 6. Remaining formal/theorem-port tasks

FK01  Port a quantitative Kronecker/torus-box lemma with explicit dependence
      on dimension, Fourier cutoff, small-divisor gap and interval length.

FK02  Port the classical upper zero count N(T)=O(T log T) for the exact
      Mathlib multiplicity convention.

FK03  Build a smooth product phase-box localizer centered at -pi/2.

FK04  Show positive localizer value implies the weighted Fejer defect bound.

FK05  Fit the translated interval [Y-1,2Y+1] rather than only [0,Y].

None of FK01--FK05 is a new Montgomery research conjecture; the only
unproved arithmetic input of this face route is the finite-scale small-divisor
law itself.

## 7. Consequence

Once the bridge is formalized:

  CanonicalFaceSlackFiniteScaleLI
    -> WA05
    -> WA02
    -> cubic sign transfer
    -> WA03.

The novel upper H4 leaf remains independent and open.

## 8. Effective-Kronecker cutoff correction

The preceding entropy-only formulation was too weak.

Weber's localized effective Kronecker theorem makes the coefficient range
explicit. To obtain phase accuracy 1/omega for N frequencies, its small
divisor parameter Xi is taken over integer vectors satisfying approximately

  max |u_j| <= 6 omega log(N omega/C0).

Its hitting-time bound has the form

  T_hit <= [C omega sqrt(log(N omega))]^N / Xi.

Therefore a WA07 cutoff Q(H) cannot be merely any unbounded sequence.
It must leave room for some omega(H)->infinity such that

  omega(H) log(N(H) omega(H)) << Q(H).

A convenient schedule-level sufficient condition is

  Q(H)/log(2+N(H)) -> infinity.

For example, choose schematically

  omega(H) ~ sqrt(Q(H)/log(2+N(H))).

Then omega->infinity and omega log(N omega)=o(Q) after harmless
constant adjustment.

The source structure FaceKroneckerSchedule now records this additional
condition as cutoff_over_log_dimension_atTop.

The complete schedule conditions are therefore

  Q(H) -> infinity,
  Q(H)/log(2+N(H)) -> infinity,
  N(H) log(2Q(H)+1) = o(H^(faceTimeExponent slack)).

The second condition is not cosmetic: it is what permits phase accuracy to
tend to zero in a localized effective-Kronecker theorem.

With the small-divisor law

  Xi(H) >= C exp(-H^(1+epsilon_r)),

the logarithm of Weber's hitting-time bound is controlled by

  H^(1+epsilon_r) + O(N(H) log Q(H)),

and both terms are o(H^(1+1/(r+1))) under the registered schedule.

Thus the corrected minimal face route is still substantially weaker than
full ELI, but it is stronger than arbitrary entropy-limited cutoff cofinality.
