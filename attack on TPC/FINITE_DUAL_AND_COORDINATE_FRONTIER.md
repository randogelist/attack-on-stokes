# Finite dual inversion and coordinate frontier (B-Tier)

Original conditional package: 0f4650307e6771fd1bd7659fa3f5b8d6974d08fe.
This is a lateral TPC investigation, not a change to the root MMSM goal.

## Explicit exact finite dual inversion

Fix X >= 2. Set omega_m=log m, sigma_X=1/2+1/sqrt(log X).
For every n=2,...,X take a single nonnegative smooth compactly supported
bump phi, positive on an open interval. Let

    P_(n,X)(y) = product_(2<=m<=X, m!=n) (y-omega_m^2),
    A_n = integral phi(t) cos(omega_n t)^2 dt > 0.

The empty product is 1. Distinct positive omega_m give
P_(n,X)(omega_n^2) != 0. Define

    f_(n,X)(t) =
      n^sigma_X * P_(n,X)(-d^2/dt^2)[phi(t) cos(omega_n t)]
        / (P_(n,X)(omega_n^2) A_n).

This smooth compactly supported function depends on the integer lattice
and cutoff, not on the prime indicator or zeta zero measure. For each
2<=m<=X, integration by parts twice per factor, with vanishing boundary
terms, yields

    integral f_(n,X)(t) m^(-sigma_X) cos(omega_m t) dt = delta_nm.

Use the actual modulus-one character. The imported approxResponse is
the real completion correction PLUS the real continuous pole integral
MINUS the real finite primeSum. Thus correctionResponse minus
approxResponse is the finite cosine polynomial
sum_(m=2)^X Lambda(m) m^(-sigma_X) cos(omega_m t).
(The m=0 and m=1 von Mangoldt terms vanish.)
Since Real.pi times weightedStatistic cancels its 1/pi normalization,
integrating against the exact dual test gives finiteReadout = Lambda(n).
Choose zero tests outside the valid coordinate range. This proves existence
of MovingTests with FiniteDualInversion on paper, without AHVRPNT, RH or TPC.
The smooth bump, integration-by-parts construction and matching to the
literal Lean readout remain to be formalized natively.

## Localized GP/GGH certificate

Define L_(X,n)=spectralReadout(X,n)-readoutError(X,n).
The existing triangle bound yields L_(X,n)<=primeWeight(n).
If L_(X,n)>0 then n is prime, with no error estimate on other coordinates.
A single pair per tail suffices:

    for all R, exists X,n with max(R,2)<=n, n+2<=X,
      min(L_(X,n), L_(X,n+2))>0.

The new Lean receiver
AttackOnTPC.AHVRPNT_GP_GGH_TPC_COORDINATE_FRONTIER
uses the actual imported AHVRPNT proposition as a hypothesis and a
CoordinateMarginProvider. It derives the literal cofinal TPC and both
diagonal GP/GGH conditions. No new axiom/sorry is introduced. This is
a coordinate-local alternative to the earlier summed-margin receiver.

The new open analytical task is to derive this pair of positive lower
endpoints for the explicitly constructed dual family from AHVRPNT.
It cannot be inferred merely from fixed compact-test convergence.
For fixed T and m=n+1 the duality conditions imply, by the Lipschitz
bound on cosine and log(1+1/n)<=1/n,

    ||f_(n,X)||_1 >= n^(sigma_X+1)/T

whenever the test is supported in [-T,T] and n+1<=X.
Thus no fixed-support uniformly L1-bounded family of exact tests can
provide the whole inverse. In fact the fixed-test convergence only
controls each individual test, not the diagonal cutoff sequence.
A new quantitative or structural correlation argument is required.
No arbitrary zero-dependent test selection is permitted as a substitute
for the prime-independent explicit family.

## Evidence boundary

Finite dual inversion is closed on paper, not yet as a native theorem.
The coordinate receiver is prepared Lean source, not a native pass.
AHVRPNT remains the project's standing hypothesis and is not an
unconditional proof of TPC. The true infinite-pair result and full
operator-norm/essential-spectrum formalization remain open. No source
hashing, local Lean execution, CI polling or project-goal change.
