# KINGS_LINKS_URH_GEVREY_PRIME_LOCALIZATION

Branch: main. B-Tier analytical continuation; no native verification.
Exact source base: 35c8d883ede65e19bbb68ada971d6e5079742d48.
Donor: Li_47--Li_52, URH_CENTERED_VAUGHAN.md.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, compiler assignment or execution.
Scope: Li_53--Li_57, preserving all prior Links, King, Royal Court and
Master targets, and the original project goal.

## Scope

Retain the actual primitive Dirichlet coefficients Lambda(n)chi(n)
and exact principal correction r=1 for conductor one, r=0 otherwise.
The fixed conductor is q. All RH equivalences retain the actual
completed-L normalization, zero symmetry and enlarged analytic
completion scope of Li_32 and Li_39. For the universal family,
appropriate general-object analogues and exact analytic coverage
remain separate obligations.

Use the Li_48 finite principal-normalized mollifier a_U, supported
on d<=4U, agreeing with the Mobius function at d<=U, satisfying
    sum_d a_U(d)/d=0, sum_d a_U(d)log(d)/d=-1.
Set b_U=epsilon-a_U*1, with epsilon the Dirichlet convolution
identity and 1 the constant arithmetic function. Then b_U(m)=0
for m<=U, and K_U=1+sum_d|a_U(d)| << U(1+log(2U))^2.
The following new smoother and summation estimates reuse, not replace,
these identities. No new prime-cancellation hypothesis is inserted
in the unconditional factor-localization argument.

## Li_53 -- compact pole-faithful Gevrey window

Let a_j=6/(pi^2 j^2), j>=1 (here a_j are interval lengths, NOT
the arithmetic mollifier a_U(d)). Let B be the probability measure
obtained by convolving the uniform probability measures on [0,a_j]
over all j. Equivalently take the law of the sum of independent
uniform random variables on these intervals. The random series
converges uniformly since sum a_j=1; B is supported on [0,1].

Its Laplace transform is the entire function
    Bhat(z)=prod_(j>=1) (1-exp(-a_j z))/(a_j z),
with removable value 1 for each factor at 0. Products converge
locally uniformly: on every compact complex set a factor is
1+O_K(a_j), and sum a_j is finite. Each factor is nonzero for
Re z>0; the infinite product is nonzero there by absolute
convergence of the tail logarithms. For real xi, the product
on z=i xi is bounded by the product of min(1,2/(a_j |xi|)).
Taking the first floor(c sqrt(|xi|)) factors, for sufficiently
small absolute c>0 and large |xi|, bounds it by
C exp(-c' sqrt(|xi|)). In particular every polynomial times
the Fourier transform is integrable. Fourier inversion gives
a nonnegative C-infinity density B, supported on [0,1], with
integral one. Use the same letter for that density.

A direct derivative bound follows from distributional convolution:
differentiate the first N uniform interval measures once each.
The resulting signed measures have total variation 2/a_j.
The (N+1)st uniform measure has density bounded by 1/a_(N+1);
convolve all remaining probability measures. Consequently
    ||B^(N)||_infinity
      <= (1/a_(N+1)) prod_(j<=N) (2/a_j)
      <= C^(N+1)(N!)^2.
Fourier inversion has already established smoothness, so these
distributional bounds apply to classical derivatives.

Use f_x(y)=y^(-1/2) B(log(x/y)) for y>0, zero elsewhere.
It is x^(-1/2) phi(y/x), phi(v)=v^(-1/2)B(-log v), supported
on [1/e,1]. It is smooth, compactly supported, and
    ||phi^(N)||_1+||phi^(N)||_infinity <= C^(N+1)(N!)^2.
To see this explicitly, for 1/e<=v<=1 write the Nth derivative
as (-1)^N v^(-N-1/2) times
    prod_(j=0)^(N-1) (D+j+1/2) B(-log v).
All coefficients of the differential polynomial are nonnegative.
If the coefficient of D^k is weighted by C^k(k!)^2, multiplying
the polynomial by D+N+1/2 multiplies the weighted coefficient
sum by at most C'(N+1)^2. Induction and the derivative bound on
B prove the assertion; the v^(-N-1/2) factor is absorbed in C^N.
The functions and all derivatives vanish at the endpoints.
Integration by parts N times and choosing N proportional to
sqrt(|xi|) yields, under the Fourier convention exp(-2 pi i xi v),
    |hat phi(xi)| <= C exp(-c sqrt(|xi|)).

The centered window T_(chi,c)(x) uses f_x and the same original
King weights and principal correction as Li_47. With the log-time
measure mu_c and causal kernel k of Li_37--Li_39,
    T_(chi,c)(e^t) = (B*mu_c)(t) = (1/2)(L B)*g_c(t),
    Laplace[T_(chi,c)(e^.)](z)=Bhat(z) E_c(1/2+z), Re z>1/2.
The identities follow from Lg_c=2mu_c and absolute Fubini.
Bhat has no zero on Re z>0, and L B is a finite integrable
compactly supported function. By Li_32, T_(chi,c)(x)=O_chi(x^delta),
delta=max(0,sup Re rho-1/2). Conversely a bound O(x^alpha),
alpha>=0, gives a holomorphic Laplace integral for Re z>alpha,
and division by Bhat excludes actual zeros with Re rho>1/2+alpha.
Thus its exact nonnegative limsup exponent is delta, and
    GRH_chi iff T_(chi,c) is bounded
            iff T_(chi,c)=O_chi((1+log x)^M) for some finite M
            iff T_(chi,c)=O_chi,eps(x^eps) for every eps>0.
As before, replacing W_c by 1 changes T by O(x^(-3/2)),
uniformly in chi and c, by Chebyshev and the compact support.

## Li_54 -- exponentially accurate genuine periodic summation

For d,y>0 put A=x/(q d y). For primitive chi, r is its mean
over one period (1 for conductor one, 0 otherwise). With the
same Fourier convention as above, Poisson summation on the
q residue classes gives
    sum_(k>=1) chi(k) f_x(d y k)
       - r integral_0^infinity f_x(d y v)dv
     = (1/q) sum_(ell!=0) G_chi(ell) hat F(ell/q),
where F(v)=f_x(d y v), extended by zero to the real line, and
G_chi(ell)=sum_(a mod q)chi(a)exp(2 pi i ell a/q).
(The positive sign corresponds to this transform convention.)
The k<=0 terms vanish. This formula includes q=1; no
multiplicative cancellation estimate on primes is used.
The bound |G_chi(ell)|<=q and scaling give
    |hat F(ell/q)| = sqrt(x)/(d y) |hat phi(ell A)|.
For A>=1, sum_(ell!=0) exp(-c sqrt(|ell|A))
<= C exp(-c' sqrt A). The additional factor A can be
absorbed by decreasing c'. Consequently
    |sum chi(k) f_x(d y k) - r integral f_x(d y v)dv|
        <= (C q/sqrt x) exp(-c sqrt(x/(q d y))), A>=1.
The constants are absolute for the chosen window. The general
bounded-variation estimate Cq/sqrt x of Li_49 holds without
a restriction on A.

Define H_(chi,U)(y;x)=sum_(m>U)b_U(m)chi(m)f_x(my).
From b_U=epsilon-a_U*1,
    H=f_x(y)-sum_d a_U(d)chi(d)sum_k chi(k)f_x(d k y).
The continuum contribution is zero: for q=1 it is a
common integral times sum a_U(d)/d, and for q>1 it vanishes
from the character mean. If y<=Y=x/(4qUR), R>=1,
f_x(y)=0 because Y<=x/4<x/e. Every d in the mollifier
support has x/(q d y)>=R. Therefore
    |H_(chi,U)(y;x)| <= C q K_U x^(-1/2) exp(-c sqrt R),
           0<y<=Y.
This removes the large-m, smaller-prime range by actual
periodic summation of chi and the divisor identity; it is
not an assumed random-sign or prime-independence bound.

## Li_55 -- thin factor localization and preserved centering

Take U fixed or U growing with x, with U<=x^u for some
fixed u<1/2 (the polylogarithmic choice below is included).
Choose V=floor(sqrt(x)/K_U), for large x. Then V>=1,
K_U(1+log x)/sqrt x=o(1), K_U V/sqrt x<=1.
All Li_47--Li_51 identities apply to the smooth f_x:
the required magnitude, variation and log-weighted
variation bounds follow from its fixed-ratio scaling.
The original standalone short Mangoldt term vanishes once
V<x/e. In particular
    T_(chi,c)(x)=sum_(p>V) log(p)chi(p)H_(chi,U)(p;x)
                   -r integral_V^infinity H_(chi,U)(y;x)dy
       +O(q K_U[(1+log x+V)/sqrt x+1/sqrt U]+x^(-3/2)).
The error includes all n=p^k, k>=2, bounded by the Li_50
uniform kernel estimate and Chebyshev for prime powers.
The continuous term is O(K_U V/sqrt x) by the exact Li_51
harmonic-prefix identity for b_U. Thus it preserves the
principal main term, rather than subtracting it twice.

Set R=A0(1+log x)^2, with A0 a sufficiently large absolute
constant so exp(-c sqrt R)<=x^(-3). Then Y=x/(4qUR)>V for
large x and each fixed q, since K_U>=1 and u<1/2.
By Li_54, Chebyshev and K_U/U<<log^2(2U), the absolute
contribution of all primes V<p<=Y is bounded by
    C q K_U Y/sqrt x exp(-c sqrt R)
       << (K_U/U) sqrt x exp(-c sqrt R)/R = O(x^(-1)).
The same bound holds for the removed continuous integral
over V<y<=Y. In particular the remaining continuous
centering integral from Y to infinity remains O(1).

Define the remaining actual centered statistic
    Z_(chi,U)(x)=sum_(p>Y) (log p)chi(p) H_(chi,U)(p;x)
                  - r integral_Y^infinity H_(chi,U)(y;x)dy.
It is supported in the thin factor range
    U<m<=x/Y=4 q U R,
    Y<p<=x/(U+1),   x/e<=mp<=x.
The equality for the continuous component uses the same
bound on m from the support of f_x. No prime terms outside
this range need a nontrivial prime cancellation estimate.
We have proved the uniform reduction
    T_(chi,c)(x)=Z_(chi,U)(x)+O_q(1+K_U/sqrt U)
for the above U,V choices, uniformly over admissible codes.

For U=floor((1+log x)^2), the remaining error is
O_q((1+log x)(1+log log(3x))^2), and
    log^2 x (up to integer rounding) < m <<_q (1+log x)^4,
    p >>_q x/(1+log x)^4.
Thus all genuinely balanced polynomial-size factor
ranges are removed at negligible cost by the new smooth
window. The remaining cancellation concerns actual large
primes paired with polylogarithmic divisor weights.
This conclusion is unconditional. It is not a bound for
Z itself.

For a fixed U>=1 the error is O_(q,U)(1), and the residual
divisor factor has m=O_(q,U)((1+log x)^2). Hence GRH_chi is
equivalent to boundedness of that particular residual, as
well as to any fixed polynomial-logarithmic upper bound.

## Li_56 -- cofinal narrow-range exponent and adjustable smoothness

For a fixed 0<u<1/2 choose U=floor(x^u) instead.
Then the same construction gives
    U<m<=O_q(x^u(1+log x)^2),
    p>>_q x^(1-u)/(1+log x)^2,   p<=x/(U+1).
Thus both factors have positive power-size lower thresholds,
but the logarithmic width of the m range is now only
O_q(log log x), rather than a fixed positive multiple of
log x. The remainder is O_(q,u)(x^(u/2)(1+log x)^2).

Let zeta_u denote the nonnegative limsup growth exponent
limsup log(1+|Z_(chi,U)(x)|)/log x. Li_53 and the two-way
error bound give
    delta_chi<=max(zeta_u,u/2),
    zeta_u<=max(delta_chi,u/2),
    delta_chi=inf_(0<u<1/2) max(zeta_u,u/2).
It suffices to take any fixed sequence u_j>0 tending to zero.
This retains the cofinal exact zero-defect formula of Li_52
with a substantially narrower bilinear range.

The smoother can also be chosen with any fixed Gevrey order
h>1: use interval lengths j^(-h)/zeta(h) instead of j^(-2).
The derivative and analytic-composition argument of Li_53
gives C_h^(N+1)(N!)^h (use the weighted coefficient norm
with weights C^k(k!)^h). Fourier decay becomes
C_h exp(-c_h |xi|^(1/h)), and Li_54 uses exp(-c_h R^(1/h)).
Choosing R=A_h(1+log x)^h gives the corresponding thin
range m<=4qUR. The constants depend on the fixed h and
window; no uniform h->1 limit or compact analytic density
is asserted. The principal centering and exact Laplace
nonvanishing hold unchanged.

## Li_57 -- exact finite mollifier pole retention

The true prime-power separation also identifies a precise
limitation of fixed-U Euler-product manipulation.
For fixed U let A_(U,chi)(s)=sum_d a_U(d)chi(d)d^(-s).
The actual residual series satisfies, on Re s>1,
    sum_m b_U(m)chi(m)m^(-s)=1-A_(U,chi)(s)L(s,chi).
The logarithmic-derivative convolution gives exactly
    (1-A_(U,chi)L)(-L'/L) = -L'/L + A_(U,chi)L'.
At a zero rho with Re rho>1/2 of the actual Dirichlet
L-function (not a principal pole), the residual multiplier
has value 1. Thus every such zero contributes the original
simple log-derivative pole with residue minus its
multiplicity. The finite polynomial correction A L' is
holomorphic there. For q=1, A(1)=0, A'(1)=1 from the two
moments; A zeta extends through 1 with value 1, so
(1-A zeta)(-zeta'/zeta) has no principal pole at 1.
For nonprincipal chi there is no principal pole.

The higher-prime-power function
    P2_chi(s)=sum_p sum_(k>=2) chi(p)^k log p p^(-ks)
is holomorphic on Re s>1/2 by local absolute convergence
(using |chi(p)|<=1 and 2 Re s>1). Thus multiplying the
prime-only Euler germ by the finite residual factor gives
    (1-A L) sum_p chi(p)log p p^(-s)
      = -L'/L + A L' -(1-A L)P2_chi(s).
It has the same genuine zero poles in the critical right
half-plane, and the q=1 principal pole is canceled.
This is a fixed-U statement, not an assertion of analytic
convergence of the moving-U thin statistic's Dirichlet
series at those poles. It proves why mere finite mollifier
centering cannot remove the actual zero obstruction.

## Remaining frontier and completion signal

KINGS_URH_THIN_LONG_PRIME_CANCELLATION:
for every fixed primitive chi, establish a polynomial
logarithmic upper bound for Z_(chi,U)(x) with
U=floor((1+log x)^2), R=A0(1+log x)^2. Equivalently use
fixed U with its bounded-error receiver or the cofinal
exponent criterion Li_56. The smoother, factor localization,
principal centering and fixed-U pole retention are proved
on paper; no estimate at the GRH-sufficient scale for Z
itself is established. A proof still needs cancellation of
the genuine prime data against the remaining divisor weights.
Universal RH additionally needs exact analytic coverage of
all intended completed-L objects and corresponding estimates
for non-Dirichlet data. No URH proof or new zero-free region
is asserted.

KINGS_URH_GEVREY_LOCALIZATION_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native pass, final
certification, database admission or binary publication.

## Successor finite dilation chain

[Li_58–Li_62](URH_DILATION_FILTER.md) replaces the sharp lower prime cutoff by a smooth short-divisor projection, evaluates the square contribution through the central L-value and records exact moving-symbol zero-mode retention. The genuine residual prime cancellation remains open; Universal RH is not proved.
