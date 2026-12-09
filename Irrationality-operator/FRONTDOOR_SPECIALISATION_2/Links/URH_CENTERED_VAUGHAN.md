# KINGS_LINKS_URH_CENTERED_VAUGHAN

Branch: main. B-Tier analytical continuation; not native-verified.
Donors: Li_39--Li_40 compact prime window at
400af47a07b533baaf7e35712ca40517ca33a30c;
Li_43--Li_46 fixed-band frontier at
7c3a8da6db0a7e6ca6560fd928a92c51beb28ed6.
Publication base: 7c3a8da6db0a7e6ca6560fd928a92c51beb28ed6.
Workflow authority observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78;
patch notes read; no pin adoption, worker assignment or execution.
The original King, Master, Royal Court and project goal remain unchanged.

## Scope and normalization

This batch uses the actual primitive Dirichlet Euler-product arithmetic
lambda(n)=Lambda(n)chi(n), not the artificial perturbations of Li_46.
It covers nonprincipal primitive characters of fixed conductor q and
the primitive principal character of conductor q=1. Write r=1_(q=1).
All RH equivalences retain the actual completed-L normalization, reflected
zeros and enlarged analytic completion scope from Li_32 and Li_39.
The universal family still needs an exact analytic realization and the
corresponding arithmetic estimates for non-Dirichlet objects.

Let B=1_[0,1]*1_[0,1]*1_[0,1] be the compact quadratic B-spline of Li_39,
and x>=1. For real y>0 define
    f_x(y)=y^(-1/2) B(log(x/y)).
This is supported in [x/e^3,x]. It equals x^(-1/2) times a fixed C^1,
piecewise smooth function of y/x, compactly supported away from zero.
Let
    T_chi(x)=sum_(n>=2) Lambda(n)chi(n) f_x(n)
                -r integral_1^infinity f_x(y)dy.
This is the undeformed Li_39 statistic at t=log x. For an admissible
King code c, T_(chi,c)(x) inserts W_c(n) only in the discrete sum.
Since W_c(n)-1<=n^(-2), the Chebyshev bound gives
    |T_(chi,c)(x)-T_chi(x)| << x^(-3/2)
as x->infinity, uniformly in c and chi. (For x sufficiently large the
support lies away from the lower integration endpoint 1.)
Under the stated analytic scope Li_39 proves GRH_chi iff T_chi(x)
is bounded, or equivalently O((1+log x)^M) for some finite M.

The purpose is to remove actual short-factor and higher-prime-power
contributions at this scale. The remaining large-prime cancellation
is not proved. This is not a new unconditional RH theorem.

## Li_47 -- arithmetic convolution and uniform Type I estimates

Use Dirichlet convolution *, constant function 1, identity epsilon
supported at n=1, and arithmetic function log(n). The actual
identities Lambda=mu*log and log=1*Lambda follow from
sum_(d|n)Lambda(d)=log n and Mobius inversion.
For ANY finite coefficient sequence a, and V>=1, the exact identity is
    Lambda=a*log + Lambda_(<=V) - a*1*Lambda_(<=V)
                       + (epsilon-a*1)*Lambda_(>V).
Indeed insert log=1*Lambda and split Lambda at V.
For a=mu_(<=U) this is the usual Vaughan identity, with
epsilon-a*1=mu_(>U)*1 supported on m>U. The finite-coefficient
variant will permit exact principal centering below.
Classical source for Vaughan's identity:
https://encyclopediaofmath.org/wiki/Vaughan_identity .
The normalizations and estimates for this window are derived here.

For any compactly supported, piecewise C^1 function F on (0,infinity),
partial summation gives
    |sum_(k>=1) chi(k)F(k)-r integral_0^infinity F(v)dv|
       <= C q (||F||_infinity+TV(F)).
For nonprincipal chi the character has period q with zero period sum,
so its summatory function is bounded by q. For q=1 compare the floor
function to v; the difference is bounded by 1. This proves the
display without any prime cancellation assumption.

Uniformly in z>0,
    ||f_x(z * .)||_infinity+TV(f_x(z * .)) << x^(-1/2).
For integer d>=1 with d<=4U and x large relative to U,
    ||log(.) f_x(d * .)||_infinity
      +TV(log(.) f_x(d * .)) << x^(-1/2)(1+log x).
This follows from the fixed-ratio support [x/(d e^3),x/d],
the scaling of f_x, and integral of 1/v over that support.
In the intended ranges the lower endpoint exceeds 1.

Apply these estimates and complete multiplicativity of chi to
Vaughan's identity with a=mu_(<=U) and r=0. The first Type I term
is O(q U(1+log x)/sqrt x), the second Type I term is
O(q U V/sqrt x) by sum_(n<=V)Lambda(n)<<V, and the standalone
Lambda_(<=V) term vanishes when V<x/e^3.
For U=V=floor(x^(1/4)), both Type I bounds are O_q(1).
Thus for each nonprincipal primitive chi the only unbounded
candidate contribution is
    sum_(m>U,n>V) (mu_(>U)*1)(m) Lambda(n)chi(mn)f_x(mn).
This is a genuine unconditional removal of both short-divisor
terms; no estimate on this remaining Type II expression is assumed.

## Li_48 -- two-moment principal-normalized finite mollifier

For integer U>=1 put
    A_U=sum_(d<=U) mu(d)/d,
    B_U=sum_(d<=U) mu(d)log(d)/d.
Define
    beta_U=(-1-B_U+A_U log(2U))/log 2,
    alpha_U=-A_U-beta_U,
and construct the finite real coefficient sequence a_U by
    a_U(d)=mu(d) for d<=U,
    a_U(2U)=2U alpha_U, a_U(4U)=4U beta_U,
    a_U(d)=0 otherwise.
The new entries are disjoint from the original support and
from each other. Substitution gives the exact two moments
    sum_d a_U(d)/d=0,
    sum_d a_U(d)log d/d=-1.
Set K_U=1+sum_d |a_U(d)|. Trivial harmonic sum estimates give
|A_U|<=1+log U and |B_U|<=C(1+log U)^2, hence
    K_U <= C U(1+log(2U))^2.
No Mertens-function cancellation is required. This is a finite
algebraic normalization, not an assertion that the adjusted
a_U coefficients equal the actual Mobius function beyond U.

Define b_U=epsilon-a_U*1. Because the a_U coefficients agree
with mu at every divisor of m<=U, b_U(m)=0 on m<=U.
For m>U,
    b_U(m)=-sum_(d|m,d<=4U) a_U(d).
In particular |b_U(m)|<=K_U. The exact Dirichlet series on
Re s>1 is sum b_U(m)m^(-s)=1-A(s)zeta(s), where
A(s)=sum a_U(d)d^(-s) is a finite polynomial with A(1)=0,
A'(1)=1. Thus the principal pole at 1 is canceled, with
a first-order normalization giving zero residual value at 1.
For the proof below no analytic continuation of zeta is needed.

## Li_49 -- exact principal centering and bounded short-factor errors

Apply the identity of Li_47 with a=a_U. In the first Type I term
use F(v)=log(v) f_x(dv). For the principal character the
continuum contribution is exactly
    sum_d a_U(d)/d integral f_x(y) log(y/d)dy
       =integral f_x(y)dy,
by the two moments. For the second Type I term, its continuum
contribution is
    sum_(n<=V) Lambda(n)/n * sum_d a_U(d)/d * integral f_x(y)dy=0.
For nonprincipal characters both continuum contributions
are zero directly. Thus for every primitive chi the first
term produces exactly the original principal centering and
the second term produces none. For x sufficiently large
that x/e^3>1 the integral over y>0 equals the required
integral over y>=1. The standalone short Mangoldt term
vanishes when V<x/e^3.

The uniform Type I error estimates from Li_47 now give
    T_chi(x)=sum_(m>U,n>V) b_U(m)Lambda(n)chi(mn) f_x(mn)
                 +O(q K_U(1+log x+V)/sqrt x).
Assume U,V are in the intended ranges, U small enough for
the stated log-weight estimate, V<x/e^3. There is no separate
unbounded principal Mertens main term.

For every real y>0 define the inner weight
    H_(chi,U)(y;x)=sum_(m>=1) b_U(m)chi(m) f_x(my).
Only finitely many m contribute locally for y>0, and m>U.
It is supported in y<=x/(U+1). Using b_U=epsilon-a_U*1,
    H_(chi,U)(y;x)=f_x(y)
        -sum_d a_U(d)chi(d) sum_(k>=1) chi(k) f_x(d k y).
The continuum term for q=1 is zero, since
sum_d a_U(d)/d=0. Uniform sampling estimates for the scaled
f_x consequently give
    |H_(chi,U)(y;x)| <= C q K_U/sqrt x,
all y>0. This bound does not require Mobius cancellation.

There is also a uniform derivative estimate, useful in the
remaining prime-weighted problem:
    |partial_y H_(chi,U)(y;x)| <= C q K_U/(sqrt x y).
Indeed f_x is C^1, with y f'_x(y) a fixed rescaled continuous
piecewise smooth compactly supported function of bounded
variation, satisfying the same O(x^-1/2) norm estimate.
Differentiate the finite local sums, write each derivative
as (1/y) times the scaled function u f'_x(u), and repeat
the sampling estimate. Its continuous part again vanishes
for the principal character. Support, magnitude and
derivative estimates all hold also at the window boundaries
by C^1 regularity of B.

## Li_50 -- long-prime-only reduction with polylogarithmic error

Take x large and choose U>=1, V>=1 as above. The contribution
from n=p^k>V, k>=2, in the Type II expression is bounded by
    C q K_U/sqrt x * sum_(p^k<=x/(U+1),k>=2) log p
       <= C q K_U/sqrt U.
Here Chebyshev gives sum_(p^k<=Y,k>=2) log p=O(sqrt Y):
the square terms are O(sqrt Y); all higher exponents together
are O(Y^(1/3)log(2Y))=O(sqrt Y).
Define the exact prime-only bilinear expression
    B_(chi,U,V)(x)
       =sum_(V<p<=x/U) (log p)chi(p) H_(chi,U)(p;x).
(The last support endpoint can equivalently be x/(U+1).)
Combining the genuine arithmetic convolution, the principal
centering and the bounded King perturbation gives
    T_(chi,c)(x)=B_(chi,U,V)(x)
       +O(q K_U[(1+log x+V)/sqrt x+1/sqrt U]+x^(-3/2)).
This is uniform in admissible King codes and primitive chi
with the displayed q dependence.

Choose
    U=floor((1+log x)^2), V=floor(sqrt x/K_U)
for all sufficiently large x, so V>=1.
The short-factor error is O_q(1), and the higher-prime-power
error is O(q(1+log x)(1+log log(3x))^2).
Moreover V is at least a constant times
sqrt x/[(1+log x)^2(1+log log(3x))^2] for large x.
Both factor lower thresholds grow. The prime variable is
larger than V, and the divisor variable larger than U.

In the Li_39 analytic scope the actual GRH_chi is therefore
equivalent to B_(chi,U,V)(x)=O_chi((1+log x)^M) for some
finite M. This equivalence includes q=1 and preserves the
original prime-window target. For U fixed (including U=1),
V=floor(sqrt x/K_U), all error terms are O_(q,U)(1), so
GRH_chi is equivalent to boundedness of that particular
long-prime bilinear expression. The growing-U version
retains a genuinely growing lower cutoff on both variables.
No upper cancellation bound for this expression is proved.

## Li_51 -- exact continuous long-prime centering

The principal long-prime expression can itself be centered
at only a bounded additional cost. The two moment conditions
and the floor function give
    sum_(m<=Y) b_U(m)
       =1-sum_d a_U(d)floor(Y/d)=O(K_U), Y>=1.
In particular the sum b_U(m)/m converges by partial
summation. For Y>=4U,
    sum_(m<=Y) b_U(m)/m
       =1-sum_d (a_U(d)/d) H_floor(Y/d),
where H_j=sum_(1<=k<=j)1/k is the harmonic number.
Using H_floor(Y/d)=log(Y/d)+gamma+O(d/Y) and the two
moments proves that the limit is zero. The bounded prefix
sum then gives the uniform tail estimate
    |sum_(m<=Y) b_U(m)/m|<=C K_U/Y, Y>=1.
No zero-free region or Mertens estimate is used here.

For the conductor-one principal character and V>=1 finite
Fubini on y>=V gives
    integral_V^infinity H_(1,U)(y;x)dy
       =integral_0^infinity f_x(u)
                     sum_(m<=u/V) b_U(m)/m du.
The prefix bound also holds when u/V<1, with empty sum zero.
Since u is in [x/e^3,x], the absolute value of this integral
is O(K_U V/sqrt x). With V=floor(sqrt x/K_U) it is O(1).

Consequently one may replace the long-prime expression by
the centered measure pairing
    Bcorr_(chi,U,V)(x)
       = integral_(V,infinity) H_(chi,U)(y;x) dPi_chi(y),
    dPi_chi(y)=sum_p log(p)chi(p)delta_p - r dy
on the positive real line, with the discrete lower endpoint
p>V (the continuous term uses y>V). The difference from B
is O(K_U V/sqrt x) for q=1 and zero otherwise. The existing
centering of the original T is not subtracted a second time;
this is a replacement of B by an equivalent bounded-error
centered expression. The error estimates of Li_50 continue
to hold, with a possible absolute constant adjustment.

The remaining bound may thus be attacked directly as a
prime-measure cancellation estimate against an explicit
short-divisor kernel of size O(q K_U/sqrt x), derivative
O(q K_U/(sqrt x y)) and support V<y<=x/(U+1).
This is more specific than the generic positive Gram
criterion. Complete multiplicativity and the literal
Mobius inverse relation were essential for eliminating
the Type I terms, and the two moment constraints were
essential for handling q=1.

## Li_52 -- exact zero-defect transfer to genuinely long factors

Let delta_chi=max(0,sup_(rho) Re rho-1/2), taking zero for an
empty zero set. Under the original Li_32 analytic hypotheses,
the smoothed zero expansion gives g(t)=e^(-t/2) S(e^t)
=O_chi(e^(delta_chi t)). Li_39 writes the compact-window
statistic as (1/2)(D B)*g where D is its third-order causal
differential operator and D B a finite signed measure
supported on [0,3]. Thus T_(chi,c)(e^t)=O_chi(e^(delta_chi t)).
Conversely, if T(e^t)=O(e^(alpha t)), alpha>=0, its Laplace
transform extends to Re z>alpha. The Li_39 multiplier
[(1-exp(-z))/z]^3 is nonzero for Re z>0, so no pole of
the corrected actual log derivative can lie at Re s>1/2+alpha.
Li_27 preserves its true zero poles. Reflection yields
delta_chi<=alpha. These arguments prove the exact exponent
    limsup_(x->infinity) log(1+|T_(chi,c)(x)|)/log x=delta_chi.
If delta_chi=0 the upper bound and nonnegativity suffice.

For the polylogarithmic U of Li_50, the error is subpower.
The same exact exponent therefore holds for B and Bcorr.
For a fixed power parameter 0<u<1/2 instead choose
    U_u=floor(x^u), V_u=floor(sqrt x/K_(U_u)).
Then V_u>=c_u x^(1/2-u)/(1+log x)^2, so both lower factor
thresholds grow as positive powers (up to logarithms).
The Type I error is O_(q,u)(1), and the prime-power error
is O_(q,u)(x^(u/2)(1+log x)^2).
Write
    omega_u=limsup_(x->infinity)
         log(1+|Bcorr_(chi,U_u,V_u)(x)|)/log x.
The two-way error bound proves
    delta_chi<=max(omega_u,u/2),
    omega_u<=max(delta_chi,u/2).
In particular if delta_chi>u/2 then omega_u=delta_chi;
otherwise omega_u<=u/2. Hence the exact cofinal identity
    delta_chi=inf_(0<u<1/2) max(omega_u,u/2)
and it suffices to take any sequence u_j>0 tending to zero.
Thus any proof of omega_(u_j)<=u_j/2 for all j would prove
GRH for the fixed chi. No such bound has been obtained.

This is a direct long-factor arithmetic formulation, not
a density statement over varying conductors. It does not
replace the remaining cancellation by an assumption of
randomness, independence, or orthogonality of the genuine
prime coefficients. In particular Type II is not bounded
by the Type I estimates; multiplying the trivial per-prime
bound by the prime mass yields only a power-sized bound.

## Remaining frontier and completion signal

KINGS_URH_CENTERED_LONG_PRIME_BILINEAR:
for each fixed primitive Dirichlet character, including
conductor one, prove the Li_50--Li_51 centered long-prime
expression has polylogarithmic growth with the explicit
U,V choice, or the cofinal positive-power criterion of Li_52.
The preceding arithmetic removal steps are proved on paper.
The genuine Type II cancellation remains OPEN. For Universal
RH the exact analytic coverage of every intended completed-L
object and corresponding non-Dirichlet estimates remain open.

KINGS_URH_CENTERED_VAUGHAN_CHAIN_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass, final
certification, database admission or theorem-binary publication.

## Successor Gevrey localization chain

[Li_53–Li_57](URH_GEVREY_PRIME_LOCALIZATION.md) replaces the quadratic spline by a pole-faithful smooth window, derives exponential periodic-summation accuracy and localizes the remaining genuine centered Type II expression to thin factor ranges. The actual residual prime cancellation remains open. Universal RH is not proved.
