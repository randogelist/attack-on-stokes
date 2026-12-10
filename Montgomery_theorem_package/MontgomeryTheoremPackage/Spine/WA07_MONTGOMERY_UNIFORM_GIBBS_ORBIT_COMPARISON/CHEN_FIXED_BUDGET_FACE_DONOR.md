# WA07-F — fixed-budget weighted Chen donor

Status: B-Tier analytical reduction.

## 1. Weighted target matches the actual face defect

For one core zero coordinate write

  d_gamma(t)=|| gamma*t/(2*pi)-3/4 ||.

Then

  1+sin(gamma*t)
    = 1-cos(2*pi*d_gamma(t))
    <= 2*pi^2 d_gamma(t)^2.

Therefore

  faceCorePositiveDefect
    <= 2*pi^2 sum_gamma w_gamma d_gamma(t)^2.

Chen's weighted l2 quantitative Kronecker theorem controls exactly the
quantity on the right.

## 2. Fixed coefficient budget

Chen's weighted bound has first term

  (pi^2/16) sum_gamma w_gamma/M_gamma^2

in the survey normalization, or equivalently the sine-polynomial version
recorded in the source receiver.

Taking a common M gives an error O(M_core/M^2). Since

  M_core << (log T)^2,

for each requested normalized defect epsilon one may choose one fixed

  M=M(epsilon)

independent of the number D=N(U_T) of core zero coordinates.

Thus the required arithmetic law need only control integer coefficients
|k_gamma|<=M for each fixed M separately.

## 3. Exact relation compatibility

The target normalized phase is 3/4 mod 1. Hence an exact relation

  sum k_gamma gamma = 0

is compatible iff

  sum k_gamma == 0 mod 4.

Chen's extended theorem permits dependent frequencies provided exact bounded
relations satisfy the target compatibility condition. This motivates

  CanonicalFaceCoreBoundedCompatibleSmallDivisor.

## 4. Rescaling from absolute zero gaps to Chen's mod-one gaps

Let D be the number of core coordinates and U=faceCoreHeight. Put

  sigma
    = 1/[16*pi*(M+1)*(D+1)*(U+1)]

and use

  lambda_gamma = sigma*gamma/(2*pi).

For |k_gamma|<=M,

  |sum k_gamma lambda_gamma| < 1/2.

Therefore distance to the nearest integer is exactly the absolute value
unless the original zero-linear form vanishes exactly.

Chen searches an integer parameter s. Return to the original log-time by

  t=sigma*s.

If the original t-interval has length L, the s-interval has length L/sigma.
If the original nonzero linear-form gap is g, the scaled mod-one gap is

  delta = sigma*g/(2*pi).

Hence

  (L/sigma)*delta = L*g/(2*pi).

The artificial scale sigma cancels completely from the localization cost.

## 5. Localization entropy

Chen's extended localized weighted estimate carries an M^D factor. For fixed
M,

  log(M^D)=D log M.

On the thin core

  U=T/(1+log T)^3,

classical zero counting gives

  D=O(U log U)=O(T/log^2 T).

Thus

  D log M=O_M(T/log^2 T).

The bounded small-divisor law allows reciprocal gap cost

  exp(T^(1+epsilon_r)),

while the critical face block has size

  exp(T^(1+1/(r+1))),

and

  epsilon_r=1/[2(r+2)] < 1/(r+1).

Therefore

  M^D exp(T^(1+epsilon_r))
    = o(exp(T^(1+1/(r+1)))).

The Chen search interval fits inside the WA07 face block.

## 6. Current source normal form

Prepared source:

  FaceCoreChenBoundedLI_uncompiled.lean
  FaceCoreChenReceiver_uncompiled.lean
  ActualMontgomeryChenReducedCapstone_uncompiled.lean.

The strongest prepared research content is

  FACE:
    CanonicalFaceCoreBoundedCompatibleSmallDivisor;

  UPPER:
    CriticalHighShellCenteredPairSumFlexibleLaw.

with all Chen approximation/localization mechanics classified as theorem-port
support rather than arithmetic research content.

## 7. Literature calibration

Chen's weighted theorem gives a weighted l2 approximation with a first term
of order sum w_n/M_n^2 and a localization term involving the finite dual
coefficient box. Gonek--Montgomery's survey explicitly notes that Chen proved
the theorem in the extended setting allowing some linear dependencies.

The project uses only this published mechanism, specialized to the thin core
and rescaled so mod-one small divisors reduce to absolute zero-linear-form
small divisors on the bounded coefficient box.

## 8. Evidence boundary

The fixed-budget small-divisor law for actual zeta-zero ordinates is unproved.
The extended Chen theorem still needs a literal Lean theorem-port.
No WA07 or Montgomery proof is claimed.
