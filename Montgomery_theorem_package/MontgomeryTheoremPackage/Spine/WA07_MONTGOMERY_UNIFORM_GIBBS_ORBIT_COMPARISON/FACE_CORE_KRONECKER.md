# WA07-F — stretched-log core Kronecker route

Status: B-Tier analytical reduction.

## 1. Core truncation

Let T be the positive-face zero height and define

  U(T)=T exp(-sqrt(log T)).

Then

  log U = log T - sqrt(log T).

The reciprocal-zero mass has leading asymptotic proportional to log^2 height.
Hence

  log^2 T - log^2 U
    = 2(log T)^(3/2) - log T
    = o(log^2 T).

So zeros in U<gamma<=T contribute only o(log^2 T) to the positive-face
amplitude and at most twice that amount to the phase defect.

Therefore WA05 does not require phase alignment of the full zero set up to T.

## 2. Core dimension

Riemann--von Mangoldt gives schematically

  N(U) ~ U log U/(2pi)

and therefore

  N(U)
    = T exp(-sqrt(log T)) log T * O(1).

This is dramatically smaller than N(T)~T log T while retaining
1-o(1) of the reciprocal amplitude.

## 3. Coefficient budget

The prepared core donor asks only for

  |k_gamma| <= Q(T),
  Q(T)=ceil(1+log T).

This is enough for a phase box whose angular accuracy tends to zero
polylogarithmically.

The Fourier entropy of an N(U)-dimensional cutoff-Q localizer is at most

  N(U) log(2Q+1)
    << T exp(-sqrt(log T)) log T log log T
    = o(T).

Thus its mode entropy is negligible even before using the positive slack in
the critical time exponent.

## 4. Small-divisor law

For one fixed face slack r set

  epsilon_r=1/[2(r+2)].

The proposed core arithmetic donor is

  |sum_(gamma<=U) k_gamma gamma|
    >= C_r exp(-U^(1+epsilon_r))

for nonzero integer vectors within the logarithmic coefficient budget.

This is `CanonicalFaceCoreLogarithmicLI`.

Since

  U^(1+epsilon_r)
    = T^(1+epsilon_r)
      exp(-(1+epsilon_r)sqrt(log T)),

while the allowed block satisfies

  log X = T^(1+1/(r+1)),

and epsilon_r<1/(r+1), the reciprocal small-divisor cost is
o(log X).

Together with the entropy estimate above, there is abundant exponential room
for a quantitative torus-box hitting argument.

## 5. Direct phase-box route

The intended theoremic bridge is a quantitative Kronecker/Erdos--Turan type
statement:

  core small-divisor gap
  + finite Fourier phase-box localizer
  + entropy < log(block length)
  -> one block time with every core phase within delta_T of -pi/2.

Choose any delta_T->0 slowly enough for the logarithmic Fourier cutoff.
Then

  1+sin(-pi/2+u) <= u^2/2

gives

  core defect <= O(delta_T^2) * core mass
              = o(log^2 T).

The omitted tail contributes o(log^2 T), so the full defect is o(log^2 T).

This directly supplies WA05. No independent-model MGF comparison is logically
required.

## 6. Relation to full ELI

`FaceCoreKronecker_uncompiled.lean` defines `FaceCoreClassicalAdmission` and
proves

  CanonicalEffectiveLI
  + FaceCoreClassicalAdmission
  -> CanonicalFaceCoreLogarithmicLI.

The admission facts are classical zero-count ports:

  U(T)>=2 eventually,
  Q(T)<=N(U(T)) eventually.

Thus full Lamzouri ELI remains a stronger donor, but the actual WA07 face
arithmetic input is now substantially weaker in three independent ways:

  1. only zeros gamma<=T exp(-sqrt(log T));
  2. only coefficients O(log T), not N(T);
  3. only one slack-specific exponent, not every epsilon>0.

## 7. Remaining face tasks

FC01  Port reciprocal-zero mass asymptotic/partial summation to prove
      FaceCoreTailMassNegligible.

FC02  Prove the exact finite inclusion inequality
      FaceCoreToFullDefectBridge.

FC03  Port a quantitative torus-box/Kronecker theorem with explicit
      dimension, cutoff, gap and interval-length dependence.

FC04  Instantiate that theorem with the core frequency vector and shifted
      target phase -pi/2.

FC05  Deduce the full WA05 witness and reuse cubic sign transfer.

FC01--FC05 are theorem-port/bridge work. The only arithmetic research input
in this route is CanonicalFaceCoreLogarithmicLI.

## 8. Evidence boundary

No small-divisor theorem for actual zeta zeros is proved here. No WA05 or
Montgomery closure is claimed. The reduction only narrows the exact face
research input.


## 9. Safety correction: active donor versus exploratory weakening

The stretched-log CORE TRUNCATION is retained.

However, the earlier proposal to reduce the integer coefficient budget all
the way to O(log T) is not yet a proved sufficient condition for the required
extreme phase hit.

A direct phase-box proof has a high-dimensional localization cost. Without an
explicit quantitative theorem showing that this cost is controlled by the
logarithmic coefficient range, one must not promote

  CanonicalFaceCoreLogarithmicLI

or

  CanonicalFaceEntropyLimitedLI

to an active donor.

The safe literature-backed core donor is instead

  CanonicalFaceCoreEffectiveLI:

  for U=T exp(-sqrt(log T)),
  for the one slack-specific epsilon_r,
  retain Lamzouri's full coefficient budget N(U), but only on the core zeros
  gamma<=U.

This remains substantially weaker than full CanonicalEffectiveLI because:

  * only the cofinal stretched-log core heights U are used;
  * U/T=exp(-sqrt(log T))->0;
  * only one epsilon_r is needed for each fixed slack, rather than all
    epsilon>0.

The source proves

  CanonicalEffectiveLI
  + FaceCoreHeightEventuallyTwo
    -> CanonicalFaceCoreEffectiveLI.

The intended safe literature transport is

  CanonicalFaceCoreEffectiveLI
    -> [Lamzouri MGF argument at height U]
    -> core phase hit
    -> theoremic core/tail receiver
    -> WA05.

The logarithmic and entropy-limited coefficient laws remain useful exploratory
targets for a future direct quantitative-Kronecker theorem, but are not used in
the current B-Tier closure chain.
