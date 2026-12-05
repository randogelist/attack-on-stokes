# Fixed-anchor HVR / AHVRPNT extraction (B-Tier)

## Why the moving family is delicate

The Fourier multiplier of the normalized Poisson kernel at width b is
exp(-b|omega|). At the previous width b_X=1/sqrt(log X), the multiplier
at omega=log n for n near X is about exp(-sqrt(log X)), not near 1.
Fixed-test convergence is insufficient for the moving inverse. This
observation is not a proof of failure of every earlier compact dual family.

## Two ordered limits from AHVRPNT

Use the actual modulus-one completion and multiplicity. For fixed real t
put k_t(gamma)=1/(1+(t-gamma)^2). For each integer M take the compact test
f_(M,t)(gamma)=compactCutoff(M)(gamma) k_t(gamma).

The classical bound N(T)=O(T log T) implies absolute convergence of
sum_gamma m_gamma k_t(gamma): the contribution of the dyadic annulus
2^j<=|gamma|<2^(j+1) is O((j+1)2^(-j)) for large j. No RH is needed
for the critical-line subfamily bound. The tent is bounded by 1, and is
eventually 1 at each fixed gamma. Dominated convergence therefore gives

    R(t)=sum_gamma m_gamma k_t(gamma)
        = lim_(M->infinity) lim_(X->infinity) primeStatistic(X,f_(M,t)).

Here the inner limit is the standing literal AHVRPNT hypothesis, not a
claim that an arbitrary simultaneous diagonal converges. The native
candidate uses Tannery's theorem for the outer limit, taking the literal
zero summability as an explicit input. It also proves uniqueness of any
ordered anchor with these two limit properties.

## Classical fixed-abscissa match

At s=3/2+it let C(t) be the real part of completionCorrection(chi,s)
plus 1/(s-1). The latter is the full principal pole correction, replacing
the cutoff integral. The Hadamard logarithmic derivative of xi gives
Re xi'/xi(s) as the sum of Re(1/(s-rho)) over ALL zeros, with multiplicity.
The real series is absolutely convergent at this anchor. For example,
Hadamard product and logarithmic derivative equations (3)-(4) in
https://arxiv.org/abs/2509.18963 and the standard Euler log derivative
give the following conditional identity. If the full resolvent equals
its critical-line part (in particular, under RH), then

    A(t)=C(t)-R(t)=sum_(m>=2) Lambda(m) m^(-3/2) cos(t log m).

The Euler coefficients are absolutely summable since 0<=Lambda(m)<=log m.
The full-to-critical resolvent equality is an additional RH-level bridge;
it is NOT deduced from AHVRPNT alone in this module. The existing project
PLSIAHVRPNTExhaustion models its positive off-axis defect at a real anchor.
The native matching at every vertical translate remains to be constructed.

## Abel extraction

For epsilon>0 use W_e(t)=epsilon exp(-epsilon |t|).
Direct integration of exp((-epsilon+i u)t) on the positive half-line
gives (1/2) integral W_e(t) cos(u t) dt=epsilon^2/(epsilon^2+u^2).
Thus by cos product-to-sum and absolute summability,

    integral W_e(t) cos(t log n) A(t) dt
      = sum_m a_m [K_e(log m-log n)+K_e(log m+log n)],
    a_m=Lambda(m)m^(-3/2), K_e(u)=epsilon^2/(epsilon^2+u^2).

The sum/integral interchange is valid because the absolute integrals are
dominated by 2 a_m. For fixed n>=2, log frequencies are nonnegative,
log n>0, and log m=log n iff m=n. The terms converge to a_n at n and
zero elsewhere as epsilon tends to 0 from above, dominated by 2 a_m.
This is a Tannery limit, formalized using the actual Mathlib summability
of the von Mangoldt L-series at 3/2, not a uniform moving-test estimate.

Consequently, multiplying the Abel integral by n^(3/2)/log n and
taking the limit gives exactly Lambda(n)/log n. The quarter-gap module
then gives primality iff this spectral limit exceeds 1/2.

## Cofinal frontier

Under the exact fixed-anchor match, the cofinal occurrence of two
spectral limits exceeding 1/2 at n and n+2 is EQUIVALENT to TPC.
No moving-band accuracy remains in this route. This is a new
representation, not an easier theorem solely because it is spectral.

The Lean target AttackOnTPC.FixedAnchor:
- uses AnchorSummable as an explicit native zero-summability provider;
- proves the ordered cutoff limit and uniqueness;
- prepares the unconditional coefficient Abel extraction via Tannery;
- keeps AnchorWindowIdentity explicit, containing the above conditional
  classical full-to-critical resolvent and window matching;
- reduces TPC to the cofinal spectral pair condition.

The conditional capstone uses actual AHVRPNT to identify an ordered
arithmetic anchor, not an invented zero measure. No claim is made
that the standing AHVRPNT hypothesis proves the extra resolvent match
or the shifted positivity. No new axioms or sorry are introduced.
Prepared source only; native verification and final certification
remain separate. No change to the frozen root MMSM goal.
