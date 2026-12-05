# AHVRPNT–Weil shifted edge certificate

The earlier Universal RH receiving spine passed at 3e1c6cc807e58b5a467a568e44ee361103d9eb92,
run 47570057483, job 145830646422. This new work replaces its assumed normalized
Abel-limit input by a concrete fixed-test construction. It does not derive TPC
from RH or AHVRPNT alone.

## Fixed tests and normalization

For n>=2 let omega=log n and d=half the smaller adjacent logarithmic gap.
Define T_d(u)=max(0,1-|u|/d), B_n(u)=T_d(u-omega)+T_d(u+omega).
Direct monotonicity of log proves B_n(log m)=delta_(m,n) for m>=2
and B_n(0)=0. The real test
  h_n(t)=d/pi * sinc(d*t/2)^2 * cos(omega*t)
has angular Fourier transform B_n: integrate the tent explicitly with
the inverse Fourier convention (1/(2*pi)) integral B_n(u) exp(i*t*u) du.
Each tent has inverse d/(2*pi)*sinc(d*t/2)^2 times the appropriate
exponential; adding the conjugates gives the displayed formula. Fourier
inversion applies since the band and test are integrable. The complex sinc
has a removable singularity; the test is entire, even, real on R, and
O((1+|Re t|)^(-2)) in every fixed horizontal strip.

For the zeta explicit formula use Proposition 5 of
https://doi.org/10.1007/s00209-021-02820-9
(the authors use cyclic rather than angular Fourier frequency).
The factor 1/pi multiplies the positive-frequency Mangoldt sum.
The zero-frequency term is zero. The real pole term 2*h_n(i/2) is
2*d/pi*(sinh(d/4)/(d/4))^2*cosh(omega/2). The correction adds
the actual 1/(2*pi) digamma integral. Under principal strip RH,
the full nontrivial zero statistic equals the actual principal critical
zero statistic, including multiplicities. Thus
  sum_gamma m_gamma h_n(gamma)
    = correction(n) - (1/pi) sum_{m>=2} Lambda(m)/sqrt(m) B_n(log m).
The native provider WeilBandFormula contains this classical identity,
including the Fourier transform and exact xi zero match, not its proof.
The native code proves the band isolation and evaluation of the series.

## Ordered AHVRPNT limits

The explicit bound (1+t^2)|h_n(t)| <= d/pi*(1+(2/d)^2) follows from
|sinc x|<=1 and x*sinc x=sin x. Classical N(T)=O(T log T) implies
sum_gamma m_gamma/(1+gamma^2)<infty via dyadic shells; the native provider
ZeroKernelSummable is that single summability statement, and it follows
from the older AnchorSummable assumption at t=0. The native candidate
uses Tannery to establish each actual zero cutoff limit with this one
dominating kernel. The fixed compact test is cutoff(M)(t)*h_n(t).
AHVRPNT supplies the inner limit for each M,n. No interchange of limits
or simultaneous expanding-band bound is assumed.

The normalized readout is the literal correction minus the zero
statistic times pi sqrt(n)/log(n). The band formula implies its exact
von Mangoldt ratio. The finite arithmetic and middle readouts use the
actual project primeStatistic and zeroStatistic, respectively.

## Shifted edge

For each fixed R,N,k use the previous atomWeight(A,n)=2^-n b_n b_(n+2)
and edgeNode(n)=1-1/max(n,2), and define
  J(R,N,k; A)=sum_{0<=n<=N} atomWeight(A,n)(edgeNode(n)^k-edgeNode(R)^k).
The 0,1 terms vanish. If no twin prime starts above R, every summand
is nonpositive. If a twin starts at n>R, let N=n. Its positive moment
term bounds the first sum below by w_n*t_n^k; the subtraction is
bounded above by Z*t_R^k, with Z finite and positive. For sufficiently
large k, Z*(t_R/t_n)^k < w_n, giving J>0.
Thus cofinal finite positive margins are equivalent to TPC under
exact reconstruction. Finite sums, products and max are continuous,
so the ordered limits of the actual AHVRPNT margins agree with J.
The native receiver proves the equivalence and connects it to the
already compiled Hausdorff edge, HXY, GP and GGH endpoints.

The isolated admitted module introduces three named providers:
classical zero-kernel summability, classical explicit formula for
the literal band test, and cofinal positive ordered shifted margin.
The last is the TPC-strength frontier. Universal RH and its actual
principal-zeta coverage remain explicit theorem premises. The existing
AHVRPNT hypothesis is reused. No new axioms in the two core modules.
No local compilation, provider pin change, or evidence promotion.
Native target +AttackOnTPC.WeilShiftedAdmitted:leanArts; worker leaner-e-01.
