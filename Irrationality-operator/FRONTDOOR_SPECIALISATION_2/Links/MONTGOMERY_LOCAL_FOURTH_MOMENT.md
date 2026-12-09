# KINGS_MONTGOMERY_LOCAL_FOURTH_MOMENT

Branch: main. B-Tier analytical continuation; no native verification.
Mathematical donor: 406028af85c6eeecb40fc57bdc9d84d5ea8629ca,
MONTGOMERY_CENTERED_HL_AGGREGATE.md (Li_95--Li_99).
Publication base: 406028af85c6eeecb40fc57bdc9d84d5ea8629ca.
Workflow authority observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, compiler assignment or execution.
Scope: Li_100--Li_104, additive to Links; the previous Montgomery,
Master, URH, Royal Court and frozen project-goal targets are unchanged.

## Scope and main result

Use the actual ordinary-zeta Chebyshev function and Li_89 notation:
    E(t)=exp(-t/2)[psi(exp t)-exp t],
    S_h(t)=exp(-t/2) integral K(u)
                      [psi(exp(t+u/h))-exp(t+u/h)] du,
    B_h(t)=S_(2h)(t)-S_h(t).
Here K is the fixed even nonnegative smooth probability kernel supported
on [-1,1]. W(v)=F(v)-F(2v), F(v)=integral_(-infinity)^v K(u)du.
The literal compact wavelet identity of Li_89 is retained.

The selected target is the exact upper envelope
    limsup_(t->infinity)|E(t)|/(log log t)^2 <= 1/(2 pi),
followed by the lower extremal inequalities of Li_81 (or ELI).
We explicitly assume ordinary RH for the spectral estimates.
RH, the upper-envelope arithmetic provider and the lower-extremum
provider remain open. No conjecture closure, new zero-free region
or literature priority claim is made.

The principal improvement is a local-in-log-time, fixed-order-four
receiver. It trades the growing NEAR moment order in Li_92 for
stronger locality of the moment bound and substantially relaxes
the required moment size relative to the Gaussian prediction.
It is an alternative sufficient condition, not asserted to be
implied by the previous averaged NEAR/FAR providers.

## Li_100 -- local terminal cutoff and RH interpolation

Let X be any sufficiently large real number, Y=log X, and use
    I_X=[Y-2,Y+2], J_X=[Y-1,Y+1].
Put H=log log X and take h_j=2^j H. Choose the least integer J
with h_J>=sqrt(X); then sqrt(X)<=h_J<2sqrt(X).

The exact telescoping identity is
    S_(h_J)(t)=S_H(t)+sum_(j=0)^(J-1) B_(h_j)(t).
For x in [X,2X], t=log x, the one-sided monotonicity comparison
of Li_89 gives
    E(t)<=exp(1/(2h_J)) S_(h_J)(t+1/h_J)+O(1),
    E(t)>=exp(-1/(2h_J)) S_(h_J)(t-1/h_J)-O(1).
Indeed the comparison cost is O(exp(t/2)/h_J)=O(1).
For large X the shifted times are in J_X, because log 2<1.
The comparison is unconditional and respects the right-continuous
psi convention. This removes the need to estimate any wavelet
beyond the local square-root terminal cutoff. In particular
the largest frequencies in the old log-block FAR range are
not needed on every x-cell.

Under RH the Li_91 smoothed explicit formula gives, uniformly
on I_X and h>=2,
    |B_h(t)|<<log(2h), |B'_h(t)|<<h log(2h),
    integral_(I_X)|B_h(t)|^2 dt<<log^2(2h)/h.
For the local mean square, apply a fixed smooth nonnegative
majorant of [Y-2,Y+2], translated from the origin. Its Fourier
transform has the same absolute rapid decay for every Y.
Group zero coefficients into unit ordinate intervals and use
the Li_80 row-sum argument and Li_91 squared-mass bound.
This proves the displayed bound with an absolute constant
for the fixed kernel. No factor Y from the old long log-block
normalization is needed. The archimedean contribution is
O(exp(-Y/2)h^(-2)).

For comparison with the previous FAR receiver, elementary
integer counting in the compact wavelet support and
Lambda(n)<=log n give
    sup_(I_X)|B_h| << sqrt(X)log X/h, 2<=h<=C X,
for every fixed C>0. Here the number of possible integers
is O(X/h+1)=O_C(X/h); the original continuous subtraction
is also bounded by O(sqrt X/h). Thus
    integral_(I_X)|B_h|^4 dt
         <<_C X log^2 X log^2(2h)/h^3.
In particular for X^(2/3)<=h<=C X, this is
O_C(log^4(2h)h^(-3/2)), the old FAR scale. The local
prime-power comparison of Li_90 gives
    |P_h-B_h|<<log X/h+log X log log(3X)/sqrt X
on this cell. Its fourth power is negligible at that scale
in the displayed range, as is the integer quadrature error.
Hence P_h and the integer-centered C_h of Li_95 satisfy the
same bound there. This improves the trivial small-window
cutoff of Li_97 from lengths below X^(1/6) to lengths of
order X^(1/3) (under RH). It is not a solution to the
needed band h<sqrt X; the improved region lies above
the new terminal cutoff.

## Li_101 -- fixed fourth moment logarithmic-saving receiver

For one block h and t0 in J_X let b=|B_h(t0)|.
The derivative bound of Li_100 implies |B_h|>=b/2 on a
one-sided subinterval of I_X of length
    c b/[h log(2h)].
The absolute constant c can be chosen small enough that
the interval length is at most 1, using |B_h|<<log(2h).
The case b=0 is trivial. Integrating the fourth power gives
    sup_(J_X)|B_h|^5
         << h log(2h) integral_(I_X)|B_h(t)|^4 dt.

Consider the following OPEN LOCAL-4 provider: for some fixed
eps>0 and constant C, uniformly for all sufficiently large X
and h_j=2^j log log X<sqrt X,
    integral_(I_X)|B_(h_j)(t)|^4 dt
                <= C/[h_j log^(6+eps)(2h_j)].
A slightly different terminal convention that includes the
last h below sqrt X is immaterial. This is a local integral
on a fixed-length log-time interval, not a normalized
integral over [Y,2Y] as in Li_92.

The persistence inequality gives
    sup_(J_X)|B_h|<<log^(-1-eps/5)(2h).
Summing over the dyadic grid and extending to infinity,
    sum_j sup_(J_X)|B_(h_j)|
         <<_eps (log H)^(-eps/5)=o(1).
The elementary integral test applies because
log(2h_j)=log(2H)+j log 2. Li_91 supplies the low part
    |S_H(t)| <= (log H)^2/(2 pi)+O(log(2H)).
Thus the exact telescoping and one-sided comparison in Li_100
would prove
    |E(t)| <= (log log t)^2/(2 pi)+O(log log t)
for all sufficiently large t, using log H=log log Y and
t in [Y,Y+log 2]. The terminal exponential factors only
add o(1) to this upper bound. The lower-extremum provider
remains independent.

This demonstrates that no growing moment order is needed
if one proves the stated stronger local uniformity.
For example the local power bound
    integral_(I_X)|B_h|^4 dt<<log^4(2h)h^(-1-kappa)
for any fixed kappa>0 implies LOCAL-4 for large X.
The logarithmic-saving form is much weaker in size than
that power-saving bound. RH alone currently gives the
basic interpolation bound O(log^4(2h)/h) on I_X, from
the supremum and mean square of Li_100; it does not give
the missing logarithmic saving. The difference in the
required moment size is a factor log^(10+eps)(2h).
It is not justified to transfer the earlier averaged
NEAR/FAR estimates to this local assertion without
additional arguments.

## Li_102 -- conventional additive short-interval fourth-moment input

Define, for real x and positive integer ell,
    Delta_ell(x)=psi(x+ell)-psi(x)-ell,
    A_4(X,ell)=(1/X)integral_X^(2X)|Delta_ell(x)|^4 dx.
Here integer ell is enough for the discrete partial summation
receiver. Real X is allowed. Fix a sufficiently large
absolute C0, for example 10^4, and some eps>0.
A sufficient OPEN arithmetic input for LOCAL-4 is
    A_4(X,ell) <= C X ell/log^(6+eps)(2X/ell)
uniformly for sufficiently large X and
    X^(1/10)<=ell<=C0 X/log log X.
Only the asymptotic range where the upper endpoint is
less than X is used. It is also sufficient to impose the
condition for every fixed C0; no constant uniform in C0
is needed.

Here is the weighted-to-unweighted transport, with no
loss of four logarithmic powers from maximal prefix
estimates. For t in I_X set x=exp t, n=floor x,
D=ceil(32 X/h)+2, L=2D+1. For h in the designated grid,
x is between e^(-2)X and e^2 X, D=o(X), and L is comparable
to X/h. In particular L>>sqrt X. Every nonzero weight
    w_x(d)=W(h log((n+d)/x)), -D<=d<=D
is included, all n+d are positive, and the endpoints are
outside the support. By the mean value theorem,
    |w_x(d+1)-w_x(d)| <= C_W h/X <= C'_W/L.
Integer-versus-continuous centering of Li_95 (now with
Lambda rather than prime-only coefficients) gives
    B_h(t)=x^(-1/2)sum_(d=-D)^D [Lambda(n+d)-1]w_x(d)
                   +O(X^(-1/2)).
This follows directly from the fixed total variation
of the compact profile and the floor-function error.
For the cumulative prefix sums of the centered coefficients,
    V_l(n)=Delta_l(n-D-1), 1<=l<=L,
finite Abel summation and the uniform difference bound give
    |B_h(t)| <= C X^(-1/2) L^(-1)sum_(l<=L)|V_l(n)|
                    +O(X^(-1/2)).
The difference weights depend on x, but the displayed
domination is pointwise and does not freeze them.

Minkowski in L4(I_X,dt) reduces the bound to the arithmetic
L4 norms of these prefixes. Under t->x and then n=floor x,
dt=dx/x<<dx/X and V_l is constant on unit x-cells.
Since l is an integer, the integral of |Delta_l(y)|^4 on
each integer unit interval equals its integer left endpoint
value (apart from the endpoint of measure zero).
Thus the fourth norm of V_l is bounded by
    (C/X)integral_(c X)^(C' X)|Delta_l(y)|^4 dy
before taking the fourth root, for fixed positive c,C'.
Cover this region by finitely many dyadic cells with base
Z comparable to X. For l>=C'' X^(1/10), the proposed
additive hypothesis applies on every such cell:
l<=L<=C''' X/H<=C0 Z/log log Z for the fixed C0 above.
Moreover log(2Z/l)>=c' log(2h) uniformly.
We obtain
    ||V_l||_(L4(I_X)) << (X L)^(1/4) log^(-(6+eps)/4)(2h).
For the remaining smaller l, the elementary bound
|V_l|<<l log X<<X^(1/10)log X suffices.
After the outside X^(-1/2) factor, this is
O(X^(-2/5)log X), negligible compared with
h^(-1/4)log^(-(6+eps)/4)(2h) for h<=sqrt X.
The quadrature error is negligible as well.
Hence the proposed additive condition yields
    ||B_h||_(L4(I_X)) << h^(-1/4)log^(-(6+eps)/4)(2h).
Raising to the fourth power gives LOCAL-4 of Li_101.
The argument needs the full moving-length uniformity
specified in the additive input. No actual upper bound
for these fourth moments at that scale is established here.

For comparison, the Montgomery--Soundararajan fourth-moment
conjecture predicts A_4(X,ell) asymptotic to
    3 ell^2 log^2(X/ell)
uniformly in the usual range
(log X)^(1+eta)<=ell<=X^(1-eta), for each fixed eta>0.
See de la Breteche and Fiorilli, On a conjecture of
Montgomery and Soundararajan, Math. Ann. 381 (2021), 575--591,
Conjecture 1.1, https://arxiv.org/abs/2009.05760 .
See also Montgomery and Soundararajan, Primes in short intervals,
https://arxiv.org/abs/math/0409258 .
Only the conjectural upper bound is used in this comparison.
Since
    ell^2 log^2(2X/ell) /
      [X ell/log^(6+eps)(2X/ell)]
      = (ell/X)log^(8+eps)(2X/ell),
the proposed additive input is much weaker than the Gaussian
scale in every range where X/ell->infinity uniformly.

## Li_103 -- RH additive second moment and connected fourth correlation

The additive variance has the required uniform bound under
RH, without any fourth-order arithmetic hypothesis:
    A_2(X,ell)=(1/X)integral_X^(2X)|Delta_ell(x)|^2 dx
             << ell log^2(2X/ell), 1<=ell<=X.
For clarity, prove it with the same zero estimates as Li_91.
Put h=X/ell. The unsmoothed explicit formula for Delta,
at almost every x, has zero terms
    -sum_rho [(x+ell)^rho-x^rho]/rho
with rho=1/2+i gamma under RH. The archimedean difference
is bounded uniformly. Grouping by unit ordinate intervals
as in Li_80 bounds the square of the L2 norm of an
exponential sum on any bounded-length log interval by
a constant times the sum of squared coefficient masses.
The constant is uniform in the translate. The high-ordinate
tail with |gamma|>h and coefficients 1/rho has such a
bound O(log^2(2h)/h); the low sum with unit coefficients
has squared-mass bound O(h log^2(2h)). Both signs and
multiplicities are included. The zero sum in the explicit
formula converges locally in L2, as in Li_91, and its
a.e. identification is the classical half-weight formula.

For the low terms, use exactly
    [(x+ell)^rho-x^rho]/rho=integral_0^ell (x+v)^(rho-1)dv.
For each fixed v, the normalized L2 norm over [X,2X]
of the low integrand is O(X^(-1/2)sqrt h log(2h))
by the change of variable log(x+v). Minkowski over v
bounds the low contribution by O(sqrt ell log(2h)).
For the high terms, the two endpoints separately have
normalized L2 norms O(sqrt X log(2h)/sqrt h)
by the high-tail estimate and log changes of variable.
This is the same bound. The bounded remainder is
absorbed because ell>=1. Passing to the L2 limit proves
the displayed variance estimate. This is the classical
RH Selberg-type bound, written here in the exact needed
additive normalization; see also the discussion in
https://openmaths.org/courses/NT-ZETA/NT-ZETA-19.html .
It is not a new unconditional prime variance theorem.

For uniform x on [X,2X], let Z=Delta_ell(x), mu=E Z and
V=E[(Z-mu)^2]. Define the fourth cumulant
    C4(X,ell)=E[(Z-mu)^4]-3V^2.
From the proved second moment,
    |mu|^4+V^2 << ell^2 log^4(2X/ell).
Compare this with A=X ell/log^(6+eps)(2X/ell), the
target of Li_102. The ratio of that bound to A is
    O(log^(10+eps)(2h)/h).
It tends uniformly to zero in the specified moving range,
since h>=log log X/C0 tends to infinity.
Therefore under RH the additive fourth-moment hypothesis
of Li_102 is EQUIVALENT to
    max(0,C4(X,ell)) << X ell/log^(6+eps)(2X/ell)
in that range. The forward direction uses
|Z-mu|^4<=8(|Z|^4+|mu|^4); the reverse uses the
definition of C4 and |Z|^4<=8(|Z-mu|^4+|mu|^4).
The already controlled mean and disconnected pair
contributions are negligible at the target scale.

For integer X and ell, averaging over real x in
[X,2X] is exactly averaging over integer n in
{X,...,2X-1}. Thus Z=sum_(d=1)^ell a_d(n),
a_d(n)=Lambda(n+d)-1. Set
    a'_d=a_d-E_n a_d.
The exact connected four-point expression is
    C4(X,ell)=sum_(d_1,d_2,d_3,d_4<=ell)
      [ E_n(prod_i a'_(d_i))
        - E_n(a'_(d_1)a'_(d_2)) E_n(a'_(d_3)a'_(d_4))
        - E_n(a'_(d_1)a'_(d_3)) E_n(a'_(d_2)a'_(d_4))
        - E_n(a'_(d_1)a'_(d_4)) E_n(a'_(d_2)a'_(d_3)) ].
This follows by multilinearity of the fourth cumulant, or
direct expansion. All four indices here include repetitions.
In the long relative intervals of the new receiver, we do
NOT claim that all repeated-index contributions are
individually negligible. The pair-factorized aggregate
is controlled because the actual covariance is controlled
by RH, not because individual diagonal terms are small.
This is an exact alternative to Li_97's singular-series
error representation, not an implication from the existing
Master fixed-pattern affine law.

## Li_104 -- mesoscopic conditional closure and remaining transition region

Assume the classical Montgomery--Soundararajan fourth-order
upper prediction only in its stated usual range (for each
fixed eta>0), not for all ell=o(X). Fix any a with 0<a<1/2.
For wavelets h>=X^a and h<sqrt X, the prefix lengths
in Li_102 that are at least C X^(1/10) and at most L
are in the usual conjectured range on every Z comparable
to X: they exceed a fixed positive power of X and
are <=C X^(1-a)<=Z^(1-a/2) for sufficiently large X.
Use the classical fourth-moment upper bound in the
Abel receiver with
    ||V_l||_4 << sqrt(L) sqrt(log(2h)).
Indeed l log(2Z/l) is increasing for l<=Z for the
relevant range, and L is comparable to X/h.
The shorter prefix errors are negligible as before.
Consequently in this fixed-power wavelet range the
classical MS conjecture would give
    integral_(I_X)|B_h|^4 dt <<_a log^2(2h)/h^2.
In particular it would provide LOCAL-4 on this region;
the sum of the suprema of these high wavelets would be
o(1), under RH, by Li_101. No stronger short-interval
moment asymptotic is presumed. If a desired moment
range starts only at a positive power of X, it does
not supply this conclusion for h that grows
subpolynomially in X.

Accordingly the genuine transition-range obstacle can
be isolated as the local logarithmic-saving fourth
moment for h>=log log X with log h/log X tending
to zero. More precisely, conditional on RH and the
usual MS fourth-moment conjecture, it suffices to
supply LOCAL-4 uniformly for
    log log X<=h<=exp(o(log X))
with a cutoff that covers the otherwise uncontrolled
transition scales. One rigorous interpretation avoids
an unspecified o-expression: if LOCAL-4 fails with
the fixed log power, any sequence of violations with
unbounded ratio to its target must satisfy log h/log X->0
after passage to a subsequence, because the classical
MS conjecture bounds the ratio uniformly on h>=X^a
for every fixed a>0. This observation does not give a
uniform cutoff rate or interchange constants as a->0.
The classical conjecture itself is open.

The precise new sufficient upper provider is
    KINGS_MONTGOMERY_LOCAL_FOURTH_LOG_SAVING,
namely LOCAL-4 of Li_101; it is implied by the additive
bound of Li_102, equivalently its connected-cumulant
form under RH in Li_103. The old Li_82, Li_88, Li_92
and Li_97 receivers remain registered. The new
estimates give an adaptive terminal cutoff, genuine
RH-conditional very-short-window control, a fixed-order
local upper receiver, a loss-free smooth-weight
transport, and an exact connected-fourth target.
The actual arithmetic log saving in the transition
region has not been proved. Neither the King's
algebraic independence nor the Master fixed-pattern
law supplies the required uniformity.

KINGS_MONTGOMERY_LOCAL_FOURTH_RECEIVER_STRENGTHENED_B_TIER
is a scope-limited construction signal, not proof closure.
RH, the uniform upper estimate and the lower-extremum
recurrence or ELI remain outstanding.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native work pass,
final certification, database admission or theorem-binary publication.

## Successor local fractional-moment receiver

[Li_105–Li_109](MONTGOMERY_LOCAL_FRACTIONAL_MOMENTS.md) removes the derivative-based logarithmic loss using local Fourier reproduction, supplies an RH-conditional local tail estimate and a compact Gevrey absolute-moment transport. The genuine moment saving, RH and lower-extremum providers remain open. No Montgomery closure is claimed.
