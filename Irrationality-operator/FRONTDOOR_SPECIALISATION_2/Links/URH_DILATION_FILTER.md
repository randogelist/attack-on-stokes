# KINGS_LINKS_URH_DILATION_FILTER

Branch: main. B-Tier analytical continuation; no native verification.
Exact mathematical donor: 53c8c89cbc983c2b2045da3261127b1566a3ca80.
Publication base: 53c8c89cbc983c2b2045da3261127b1566a3ca80.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d57d78.
Patch notes read; no pin adoption, execution, or change of project goal.
Scope: Li_58--Li_62, additive to Links; preserves Li_01--Li_57,
the original King, Master and Royal Court targets and evidence.

## Scope and normalization

Keep the actual primitive Dirichlet arithmetic Lambda(n)chi(n)
for a fixed primitive character of conductor q>=1; r=1 for q=1
and r=0 otherwise. All GRH equivalences retain the actual
completed-L normalization, reflected zero symmetry and enlarged
completion scope of Li_32 and Li_53. No universal-family analytic
coverage is inferred from this Dirichlet construction.

Use the Li_53 nonnegative compact Gevrey-2 density B supported
on [0,1] with integral one and zero-free Laplace transform in
Re z>0. Write
    f_x(y)=y^(-1/2) B(log(x/y))=x^(-1/2)phi(y/x)
for y>0, zero otherwise. The smooth profile phi is supported in
[1/e,1] and obeys ||phi^(N)||_1+||phi^(N)||_infinity
<=C^(N+1)(N!)^2. Keep the two original centered statistics:
    T_chi(x)=sum_(n>=2) Lambda(n)chi(n) f_x(n)
                      -r integral_1^infinity f_x(y)dy;
    P_chi(x)=sum_p log(p)chi(p) f_x(p)
                      -r integral_1^infinity f_x(y)dy.
Use T_(chi,c),P_(chi,c) for the corresponding King weights W_c
inserted in the discrete sum only. The difference T_(chi,c)-T_chi
(and likewise P) is O(x^(-3/2)) by Li_53 and Chebyshev.
The functions T and P without c are undeformed, not new codes.

Let a_U be the original finite real mollifier of Li_48, or a
companion finite mollifier with the same two exact moments,
    sum_d a_U(d)/d=0, sum_d a_U(d)log d/d=-1,
agreeing with mu(d) for d<=U and supported in d<=D_U,
where U<D_U<=C_q U. Put
    b_U=epsilon-a_U*1,
    K_U=1+sum_d |a_U(d)| <<_chi U(1+log(2U))^2.
The original mollifier has D_U=4U and its K bound is absolute.
The variant in Li_61 satisfies the same hypotheses with fixed
character-dependent constants. In all cases b_U(m)=0 on m<=U,
|b_U(m)|<=K_U, and the exact arithmetic convolution is
    Lambda=a_U*log+b_U*Lambda.
This identity follows directly from log=1*Lambda.

## Li_58 -- smooth short-divisor projection with vanishing full error

Fix one smooth Gevrey-2 taper tau with 0<=tau<=1, tau(v)=1 for
v<=1 and tau(v)=0 for v>=2. For example take
tau(v)=1-integral_(-infinity)^(v-1) B(w)dw.
Its derivatives through every order have the same Gevrey type.
Set
    ell=1+log x, ell2=1+log ell,
    U=floor(ell^2), R=A0 ell^2 ell2^6,
    M=q D_U R,
where A0 is a sufficiently large absolute constant for the
fixed window and taper. The thresholds are for large x;
finite initial ranges do not enter asymptotic statements.
Then K_U<<_chi ell^2 ell2^2 and M=O_chi(ell^4 ell2^6).
In particular 2M=o(x), and K_U/sqrt(M)=O_chi(1/ell2).

Define the full inner residual and its smooth tail by
    H(y)=sum_m b_U(m)chi(m)f_x(my),
    Htail(y)=sum_m b_U(m)chi(m)f_x(my)(1-tau(m/M)).
The support condition gives Htail(y)=0 for y>x/M.
For y<=x/M put a=x/(My)>=1. In the scaled real variable
v=my/x, its profile is phi(v)(1-tau(a v)). If a>=2e, the
second factor is identically one on the support of phi.
Otherwise 1<=a<=2e, and the product Leibniz formula gives
a uniform Gevrey-2 bound C^(N+1)(N!)^2 for this entire family
of scaled profiles. Indeed each derivative of tau(a v) has
factor a^N bounded by (2e)^N, and the factorial-weighted
binomial sum is absorbed into a fixed exponential constant.
Hence its Fourier transform decays uniformly as
C exp(-c sqrt(|xi|)), exactly as in Li_53.

Insert b_U=epsilon-a_U*1 into Htail. The epsilon term at m=1
vanishes because M>=1. For the other terms apply the Poisson
summation estimate of Li_54 to
f_x(dky)(1-tau(dk/M)). The scaled profile is precisely the
family just described, and x/(q d y)>=M/(q D_U)=R.
The continuum contribution is zero: for q>1 the primitive
nonprincipal character has mean zero, and for q=1 the
integral after substituting w=dv is proportional to 1/d,
so sum a_U(d)/d=0 cancels it. Therefore
    |Htail(y)| <= C q K_U x^(-1/2) exp(-c sqrt R), y<=x/M.
Choose A0 so exp(-c sqrt R)<=x^(-3). Chebyshev now gives
    |sum_(n>=2) Lambda(n)chi(n)Htail(n)|+
             integral_0^infinity |Htail(y)|dy
      << q K_U sqrt(x)/M * exp(-c sqrt R)
      = O_chi(x^(-1)).
This is unconditional and includes higher prime powers.
No cancellation over primes has been used here.

Apply the convolution identity directly, without the
auxiliary Mangoldt cutoff V of Li_50. The Type I term
sum_d a_U(d)chi(d)sum_k chi(k) log(k) f_x(dk)
has error O(q K_U ell/sqrt x) by the bounded-variation
sampling estimate of Li_47. For q=1 its exact continuum
contribution is integral f_x(y)dy because the two moments
give sum a_U(d)/d * log y - sum a_U(d)log d/d = 1.
For q>1 it has no continuum contribution.
For x/e>1 the integral over y>0 agrees with y>=1.
The original centering is therefore exactly removed.
We obtain
    T_(chi,c)(x)=sum_(n>=2) Lambda(n)chi(n)
                         [H(n)-Htail(n)]
        + O_chi(q K_U ell/sqrt x + x^(-1)+x^(-3/2)).
Thus the old broad-range omission error is replaced by a
vanishing error, without a sharp prime cutoff or treating
the square contribution as an unknown.

## Li_59 -- exact finite dilation receiver and stable symbol

For any test statistic F defined on x>=1 put
    (D_(chi,U,M)F)(x)
        =sum_m b_U(m)chi(m) tau(m/M)m^(-1/2) F(x/m).
Here only U<m<=2M contribute, and x/m>e for the chosen
large-x thresholds. The original scaling identity
f_x(my)=m^(-1/2) f_(x/m)(y) yields the full discrete dilation
sum in Li_58. It remains to check centering.

For q=1 the full H is absolutely integrable in y: Li_54
gives exponential decay as y->0, and H=0 for y>x/(U+1).
The harmonic identity of Li_51 gives
sum_m b_U(m)/m=0 and |sum_(m<=Y)b_U(m)/m|<=C K_U/Y
for Y>=1. For eps>0 finite Fubini gives
    integral_eps^infinity H(y)dy
       =integral f_x(v) sum_(m<=v/eps)b_U(m)/m dv
       =O(K_U eps/sqrt x)
for eps small enough that v/eps>=1 on the support.
Let eps->0 to obtain integral H=0.
The truncated kernel H-Htail has integral O_chi(x^(-1))
by the tail estimate. Equivalently
    (integral f_x) sum_m b_U(m)tau(m/M)/m=O_chi(x^(-1)).
This is the principal continuum correction needed for
the finite dilation. Its inner integrals start at 1 but
x/m>e throughout the support, so they equal the integral
over positive y. The nonprincipal case has r=0.
Combining with Li_58 proves
    T_(chi,c)(x)=D_(chi,U,M) T_chi(x)
           +O_chi(q K_U ell/sqrt x+x^(-1)+x^(-3/2))
       =D_(chi,U,M) T_chi(x)+o(1).
One may also use T_(chi,c) inside the dilation: the
King perturbation contributes at most
C x^(-3/2) sum_(m<=2M)|b_U(m)| m
<< K_U M^2 x^(-3/2)=o(1). Same holds for the prime-only
statistic. No double principal subtraction occurs.

For the exact symbol define
    A_(U,chi)(s)=sum_d a_U(d)chi(d)d^(-s),
    R_(chi,U,M)(s)=sum_m b_U(m)chi(m)tau(m/M)m^(-s).
The actual twisted residual prefixes are uniformly bounded:
    sum_(m<=Y)b_U(m)chi(m)
      =1-sum_d a_U(d)chi(d)sum_(k<=Y/d)chi(k)=O(q K_U),
Y>=1. For q>1 use bounded character period sums, and for q=1
use floor(Y/d)=Y/d+O(1) and the zero harmonic moment.
Partial summation shows sum_m b_U(m)chi(m)m^(-s) converges
locally uniformly on Re s>0; it equals 1-A_(U,chi)(s)L(s,chi)
on Re s>1 and then throughout Re s>0 by analytic continuation.
For the principal character the pole at 1 is removable by
A(1)=0, A'(1)=1 and the unit residue of zeta.

Apply summation by parts to the smooth tail
(1-tau(m/M))m^(-s), with sigma=Re s>0. Its integral derivative
bound is O_tau(M^(-sigma)(1+|s|/sigma)), by the derivative
supported on [M,2M] and integral of t^(-sigma-1) thereafter.
The bounded residual prefixes therefore give
    |R_(chi,U,M)(s) - [1-A_(U,chi)(s)L(s,chi)]|
      <= C_tau q K_U M^(-sigma)(1+|s|/sigma).
For fixed compact subsets of Re s>=1/2 the right side is
O_chi,compact(1/ell2)=o(1). This is uniform in s on that
compact, even though a_U and M move with x. It is not a
uniform bound in all imaginary heights.

## Li_60 -- exact prime-square correction with vanishing remainder

Let r2=1 if chi^2 is the principal character modulo q and 0
otherwise. The classical fixed-modulus PNT in progressions
implies, for every fixed A>0,
    theta_(chi^2)(v)=sum_(p<=v)chi(p)^2 log p
          =r2 v+O_(chi,A)(v (log(2v))^(-A)).
This is the fixed-character form of Siegel--Walfisz
(e.g. K. Kedlaya, Analytic Number Theory notes, Theorem 11.5,
https://kskedlaya.org/ant/chapter-11.html ).
Prime powers omitted from psi have O(sqrt(v) log(2v))
mass by Chebyshev, absorbed into this bound for every A.
Only fixed q is used. No GRH assumption.

For x large the prime-square contribution to T_chi(x) is
    integral y^(-1) B(log x-2 log y) d theta_(chi^2)(y),
with y in [sqrt(x/e),sqrt(x)].
Its smooth weight has size O(1/y) and derivative O(1/y^2).
Stieltjes integration by parts on this fixed-ratio support
therefore gives error O_(chi,A)((log x)^(-A)).
The main term is r2/2 times integral_0^1 B=r2/2.
Powers p^k with k>=3 contribute
O(x^(-1/6)log(2x)) by Chebyshev and the compact support.
Thus for all A>0,
    T_chi(x)=P_chi(x)+r2/2+O_(chi,A)((log x)^(-A)).
This quantitative version of the Li_40 removal is for the
new Gevrey window.

The dilation coefficients have total absolute mass at most
    sum_(m<=2M) |b_U(m)|/sqrt m <= C K_U sqrt M
       = O_chi(ell^4 ell2^5).
Every x/m in the finite sum has logarithm comparable to
log x since M is polylogarithmic. Choose any fixed A>6
in the preceding prime-power estimate; its error multiplied
by the dilation mass is o(1). Hence Li_59 gives
    T_(chi,c)(x)=D_(chi,U,M)P_chi(x)
                      +(r2/2) R_(chi,U,M)(1/2)+o(1).
Using the stable symbol at 1/2 yields the precise correction
    T_(chi,c)(x)=D_(chi,U,M)P_chi(x)
       +(r2/2)[1-A_(U,chi)(1/2)L(1/2,chi)]+o(1).
This formula holds for the original Li_48 mollifier
unconditionally. Its central correction need not be bounded
for a moving U. It is an explicit known expression in the
finite mollifier and the actual central value, not an
uncontrolled prime-power sum. A crude bound on it is
O_chi(sqrt U (1+log(2U))^2), using a_U(d)=mu(d) for d<=U
and the additional O(U log^2 U) coefficients at d>U.
It is thus subpower in x. All prime factors in the
finite prime-only dilation lie in [x/(2eM),x/(U+1)].
The centering remains that of the original principal sum.

## Li_61 -- central-value-adapted three-moment companion

This is an optional new mollifier, not a change to the
original Li_48 coefficients. If r2=0 keep the original
two-moment mollifier. If r2=1 then chi is real. If
L(1/2,chi)=0 keep the original mollifier as well:
the central correction is exactly 1/2, irrespective of
any choice of a_U. If r2=1 and L(1/2,chi)!=0, construct
a new real mollifier a_U agreeing with mu(d) for d<=U.
It has three correction locations
    d_1=2qU+1, d_2=4qU+1, d_3=8qU+1.
All exceed U, are distinct and are 1 modulo q, so
chi(d_i)=1. Let
    A0=sum_(d<=U)mu(d)/d,
    B0=sum_(d<=U)mu(d)log d/d,
    C0=sum_(d<=U)mu(d)chi(d)/sqrt d.
Set a_U(d_i)=d_i z_i, where the three z_i solve
    sum_i z_i = -A0;
    sum_i z_i log(d_i/U) = -1-B0+A0 log U;
    sum_i z_i sqrt(d_i/U)
                      = [1/L(1/2,chi)-C0]/sqrt U.
The matrix has rows 1, t_i, exp(t_i/2), t_i=log(d_i/U).
Strict convexity of exp(t/2) gives nonzero determinant
for three distinct ordered t_i. As U grows the t_i
converge to log(2q),log(4q),log(8q); the limit is also
nonsingular. Thus for fixed q the inverse matrix is
uniformly bounded for integer U>=1. The right side
has size O_chi((1+log(2U))^2), since |C0|<=2 sqrt U
and harmonic bounds control A0,B0. Therefore
    sum_d |a_U(d)| = O_chi(U (1+log(2U))^2),
    D_U<=8qU+1,
and all previous estimates remain valid for this variant.
The two original moments hold exactly, along with
    A_(U,chi)(1/2)=1/L(1/2,chi).
The principal centering remains exact. The central value
is used only as a fixed normalizing constant, not as a
GRH hypothesis. For the nonzero case the construction
depends on this value; it is not an algorithm to decide
whether the central value vanishes.

With the above casewise choices, define
    e_chi=(r2/2) 1_(L(1/2,chi)=0).
The refined prime-only dilation receiver is
    T_(chi,c)(x)=D_(chi,U,M)P_chi(x)+e_chi+o(1).
The new contribution is a bounded explicit correction
and a vanishing error even with the polylogarithmic
moving U. In the central-vanishing case it is impossible
to make the square correction zero by finite
multiplication, since the residual at that zero is one.
This central-line distinction is not itself an obstruction
to GRH, which permits central zeros.

## Li_62 -- mode retention and a precise remaining contraction test

For the power mode F_s(x)=x^(s-1/2) at positive x, the
finite dilation has exactly the multiplier
    D_(chi,U,M) F_s(x)=x^(s-1/2) R_(chi,U,M)(s).
At any genuine zero rho with Re rho>=1/2, the stable
symbol estimate in Li_59 gives
    R_(chi,U,M)(rho)=1+O_(chi,rho)(1/ell2).
This is a fixed-zero or compact-zero-set estimate, not
a bound uniform in height. It is independent of the
choice of the three-moment central normalization.
Thus moving polylogarithmic filters do not erase a
genuine off-line zero mode. The full arithmetic signal
may contain other modes and cancellation; this identity
does not by itself give a pointwise lower bound for
that full signal at every cutoff.

On any compact in Re s>1, A_(U,chi)(s) tends to
1/L(s,chi): the actual truncated Mobius series converges
absolutely there, and the extra finite moment-adjustment
coefficients contribute O_chi(U^(1-sigma)log^2(2U)) for
sigma bounded away from 1. This follows for both
the original and the new companion coefficients.
The stable symbol bound then gives R->0 locally
uniformly on Re s>1. As a result one precise sufficient
analytic test is local boundedness of the entire finite
polynomials R_(chi,U,M) on every compact of Re s>1/2.
Montel compactness and the identity theorem would imply
R->0 locally uniformly there, since every convergent
subsequence is zero on Re s>1. A genuine right-half-plane
zero contradicts the preceding R(rho)->1 estimate.
Reflection would therefore prove GRH for the fixed chi.
An even more direct sufficient condition is
limsup_x |R_(chi,U,M)(s)|<1 for every fixed s in Re s>1/2.
No such bound in the critical strip has been derived.
The finite prefix estimates and stable approximation do
not establish normality there. The proposed test is
not asserted independent of classical inverse-Mobius
criteria and is not claimed to be a new zero-free region.

By the Li_61 receiver, the genuine arithmetic target
can be taken as
    KINGS_URH_DILATION_PRIME_CANCELLATION:
      D_(chi,U,M)P_chi(x)=O_chi((1+log x)^C)
      for some finite C, for every fixed primitive chi.
In the Li_53 scope the criterion is equivalent to GRH;
with the central-adapted mollifier, boundedness is also
equivalent. The exact zero-defect limsup exponent of
the dilation statistic remains delta_chi because the
difference from T_(chi,c) is bounded. The new
unconditional gains are smooth short-divisor projection
without a sharp prime cutoff, vanishing Type I/projection
remainder, and exact prime-square centering with all
other prime-power errors vanishing. No cancellation
bound on the surviving prime statistic is proved.

Universal RH additionally needs exact analytic coverage
and appropriate arithmetic estimates for all intended
completed L-objects, not just primitive Dirichlet ones.
KINGS_URH_DILATION_FILTER_STRENGTHENED_B_TIER is the
scope-limited construction signal, not proof closure.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or binary publication.

## Successor Möbius–Hardy Gram chain

[Li_63–Li_67](URH_MOBIUS_HARDY_GRAM.md) derives an all-cutoff Hardy lower bound from zero-mode retention, an exact finite divisor-Gram exponent and a cofinal subsequence receiving test. The character-specific companion does not alter the original Li_48 or Li_61 mollifiers. The critical arithmetic upper estimate and universal coverage remain open.
