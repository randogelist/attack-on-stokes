# KINGS_LINKS_URH_LOCAL_PRIME_WINDOW

Branch: main. B-Tier analytical continuation; no native verification.
Donor: Li_32--Li_36, exact construction at
3b3c0766d28f284b5d87ca26a98fedd379c300a4.
Publication base: a0bc2421605b27c60fda5e5f8ccb35527db10a99.
Workflow authority observed at workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78;
patch notes read; no pin adoption, execution, or change of project goal.

Scope: primitive Dirichlet characters, including the conductor-one
principal character. Use the actual lambda(n)=Lambda(n)chi(n),
the exact original principal correction r=1_(q=1), and the admissible
King weights 1<=W_c(n)<=2, 0<=W_c(n)-1<=n^(-2).
All fixed-character RH equivalences use the literal completed-L
realization and Li_32's enlarged analytic scope. For other completed
L-objects the generic analytic constructions apply only where their
hypotheses are supplied. No universal-family coverage is inferred.

## Li_37 -- logarithmic Fourier Gram and exact finite boundary

The infinite-cutoff kernel of Li_34 satisfies
 K_infty(u,v)=(uv)^(-1/2) kappa(log u-log v),
 kappa(d)=exp(-|d|/2)/3-exp(-3|d|/2)/6+exp(-5|d|/2)/30.
Use the Fourier convention hat f(xi)=integral f(t) exp(-i xi t)dt.
By the elementary exponential Fourier transforms,
 hat kappa(xi)=4/[(xi^2+1/4)(xi^2+9/4)(xi^2+25/4)].
This is strictly positive and of order |xi|^(-6) at infinity.

Let h(t)=1_(t>=0) exp(-t/2)(1-exp(-t))^2. Then
 hat h(xi)=2/[(1/2+i xi)(3/2+i xi)(5/2+i xi)]
and hat kappa=|hat h|^2. These identities follow by integrating
the three exponentials in h, or by direct rational combination.

For the centered finite arithmetic measure nu_X of Li_34, push
u^(-1/2)dnu_X(u) to log u and call it mu_X. Plancherel gives
 integral_R |h*mu_X|^2 dt
   =(1/(2 pi))integral_R hat kappa(xi)
       |hat mu_X(xi)|^2 dxi.
This is the infinite-time energy of the truncated measure, NOT
the original finite-cutoff energy without a boundary correction.
Indeed write A_j=integral u^j dnu_X(u), j=0,1,2, and
v=(A_0,-2 A_1/X,A_2/X^2). For x>X the truncated arithmetic sum
is exactly A_0-2 A_1/x+A_2/x^2. Thus
 Q_c(X)=(1/(2 pi))integral_R hat kappa |hat mu_X|^2
             -(1/X) v* H v,
 H_(i,j)=1/(i+j+1), 0<=i,j<=2.
The boundary term is positive semidefinite and exact by substitution
y=X/x. No assertion that this term is bounded without a separate
arithmetic estimate.

## Li_38 -- causal differential operator and localized Sobolev norm

Let the locally finite measure on the logarithmic line be
 mu= sum_(n>=2) Lambda(n)chi(n)W_c(n)n^(-1/2) delta_(log n)
       -r 1_(v>=0) exp(v/2) dv.
It is supported in [0,infinity) and may have exponential growth.
Let f(t)=exp(-t/2) S_c(exp t) for t>=0, zero for negative t.
Direct substitution proves f=h*mu, as a causal convolution
well defined locally. In distributions on the real line,
 D=(partial_t+1/2)(partial_t+3/2)(partial_t+5/2),
 D h=2 delta_0, D f=2 mu.
The identity follows either from the rational transform of h
or by distributional differentiation: h(0+)=h'(0+)=0,
h''(0+)=2. No boundary distribution is omitted.

Choose a fixed smooth nonnegative partition of unity
psi_j(t)=psi(t-j), j in Z, with support in (j-1,j+1).
Such a partition is obtained by normalizing the translates
of a compactly supported smooth bump positive on [-1/2,1/2].
Only j>=0 can contribute to mu. Let
 b_j=||psi_j mu||_(H^(-3)(R)).
Use the Fourier Sobolev norm with multiplier (1+xi^2)^(-3).
This is finite for each j (a finite atomic part and a bounded
density part on a compact interval).

Necessity of the localized bound: by D f=2 mu, duality with
H^3 test functions gives
 b_j <= C ||f||_(L2(j-1,j+1)).
Indeed integration by parts puts the three derivatives on
psi_j times the test function, whose H^3 multiplier norm
is uniformly bounded. Under RH, Li_32 gives bounded f,
so sup_j b_j<infinity.

Sufficiency: put f_j=h*(psi_j mu). Plancherel and the multiplier
in Li_37 give ||f_j||_2<=C b_j. It is zero for t<j-1.
For t>j+2, the three exponential terms in h can be paired
with psi_j mu separately. Choose a smooth cutoff equal to one
on [j-1,j+1]; the H^3 norms of this cutoff times
exp(alpha(v-j)), alpha=1/2,3/2,5/2, are bounded uniformly in j.
Duality therefore yields
 |f_j(t)|<=C b_j exp(-(t-j)/2), t>j+2.
On a unit block [k,k+1], use the full L2 bound for the finitely
many nearby j and the exponential bound for earlier j.
Local finiteness of the causal convolution justifies
f=sum_j f_j. Consequently
 ||f||_(L2(k,k+1))
    <= C sum_(0<=j<=k+2) exp(-max(k-j,0)/2) b_j.
The discrete convolution kernel is summable. Thus bounded b_j
gives bounded unit-block L2 energy, and polynomial growth
b_j=O((1+j)^M) gives Q_c(X)=O((1+log X)^(2M+1)).
Li_33 excludes off-line zeros in either case.

This proves the exact equivalences
 RH_chi iff sup_j b_j<infinity
        iff exists finite M>=0: b_j=O((1+j)^M).
The local norm involves only one bounded multiplicative interval
around exp(j); no estimates between far-separated scales are
required. It does not assert uniform control within that interval.

An unconditional frequency-tail localization also follows.
For j>=2 set x=exp(j), and write the atomic Fourier polynomial
of psi_j mu as P_j(xi). Its squared coefficient sum is O(1+j):
the supporting n lie in [x/e,ex], W<=2, and
sum_(n<=ex) Lambda(n)^2=O(x log x) by the Chebyshev bound.
The log frequencies are separated by at least c/x.
For R>=1, use a smooth Fourier weight majorizing the bands
R<=|xi|<=2R. Its transform has bound
 C R (1+R |log n-log m|)^(-2).
Expanding the square and using the log-frequency separation,
the row sums of the latter decay factor are O(1+x/R).
Cauchy--Schwarz (or the symmetric row-sum bound) gives
 integral_(R<=|xi|<=2R) |P_j(xi)|^2 dxi
       <= C(R+x)(1+j).
Summing dyadic frequency tails with the H^-3 weight yields
 integral_(|xi|>=R) (1+xi^2)^(-3)|P_j(xi)|^2 dxi
       <= C(1+j)(R^(-5)+x R^(-6)).
The centered density Fourier term is O_M(sqrt(x)(1+|xi|)^(-M))
for every integer M>=0 by integration by parts, since the
window is smooth and away from zero. It has a corresponding
weighted tail O_M(x R^(-5-2M)). Thus at R=x^(1/6) the entire
high-frequency tail is O(1+j), unconditionally. The polynomial
criterion above can be restricted to the remaining frequency
region |xi|<=exp(j/6); the finitely many early j cause no issue.
This tail bound is not a low-frequency cancellation estimate.

## Li_39 -- one compact B-spline arithmetic test, pole-faithful

A still simpler criterion avoids the family of Sobolev tests.
Let b=1_[0,1] and B=b*b*b, the fixed nonnegative quadratic
B-spline of support [0,3] and integral one. For example
 B(u)=(1/2) sum_(k=0)^3 (-1)^k binom(3,k) (u-k)_+^2.
Set T_c(t)=(B*mu)(t) for all real t. It is identically zero
for t<0. Explicitly
 T_c(t)=sum_(n>=2) Lambda(n)chi(n)W_c(n)/sqrt(n)
                B(t-log n)
          -r integral_0^infty exp(v/2) B(t-v) dv.
Only exp(t-3)<=n<=exp(t) contribute. The principal correction
for t>=3 is r exp(t/2) integral_0^3 exp(-u/2)B(u)du
 =r exp(t/2) [2(1-exp(-1/2))]^3.
For t<3 retain the original integral with lower endpoint v=0.

For Re z>1/2, absolute Fubini gives the exact Laplace identity
 L[T_c](z) = [(1-exp(-z))/z]^3 E_c(1/2+z),
where E_c is the corrected log derivative from Li_27.
The multiplier is nonzero throughout Re z>0: exp(-z) cannot
equal 1 there. Its value at z=0 is defined by the removable
limit one.

If T_c(t)=O((1+t)^M) for some finite M>=0 (or more generally
T_c(t)=O_epsilon(exp(epsilon t)) for all epsilon>0),
the Laplace integral extends holomorphically to Re z>0.
Division by the nonzero multiplier extends E_c to Re s>1/2.
Li_27 identifies its genuine zero poles, and reflection proves
RH for this exact completed function.

Conversely, under RH, Li_32 gives bounded f on the real line.
The distribution identity yields
 T_c=(1/2)(D B)*f.
Here D B is a finite signed measure: the first two derivatives
of the compact quadratic spline are locally integrable bounded
functions (the second is piecewise constant), and the third
is a finite sum of point masses. Convolution of that finite
measure with bounded f is bounded. This proves
 RH_chi iff sup_(t>=0)|T_c(t)|<infinity
        iff T_c(t)=O((1+t)^M) for some finite M>=0
        iff T_c(t)=O_epsilon(exp(epsilon t)) for all epsilon>0.
The test is evaluated for all real t>=0. A claim based only
on integer samples would need a separate anti-aliasing argument.
It is not required that the multiplier be nonzero on the
boundary Re z=0: possible cancellations of critical-line
frequencies do not affect the zero-exclusion argument.

This is a fixed compact-window arithmetic criterion, not a
proof of its bound.

## Li_40 -- prime-only exact shift and invariance

Let T_prime,c(t) denote the Li_39 statistic restricted to
primes in the discrete sum, retaining the original principal
correction (do not subtract it twice).

For t>=3 and x=exp(t), the contribution of p^k for k>=3 is
 O(x^(-1/2) sum_(3<=k<=log x/log 2) theta(x^(1/k)))
 =O(x^(-1/6) log x)=o(1),
by the elementary Chebyshev bound theta(y)=O(y), since
p^k in the window is at least x/e^3 and B and W are bounded.
The square contribution differs by o(1) from the sum with
W_c(p^2) replaced by 1, using W_c(p^2)-1<=p^(-4).

For each fixed primitive chi of conductor q, the classical
PNT in fixed arithmetic progressions implies
 theta_(chi^2)(y)=sum_(p<=y) chi(p)^2 log p
         = r2 y+o(y),
 r2=1 if chi^2 is the principal character modulo q, else zero.
The character chi^2 need not itself be primitive. Its finite
omitted primes do not affect the asymptotic. The corresponding
square contribution is the Stieltjes integral
 integral_(exp((t-3)/2))^(exp(t/2))
    y^(-1) B(t-2 log y) d theta_(chi^2)(y).
Integration by parts gives a vanishing error from the o(y)
term uniformly over this fixed-ratio interval: the test and
its derivative are O(y^(-1)) and O(y^(-2)), respectively,
with constants depending only on B. The main term is
 r2 integral y^(-1) B(t-2 log y)dy
       =(r2/2) integral_0^3 B(u)du=r2/2.
Thus, uniformly in c for each fixed chi,
 T_c(t)=T_prime,c(t)+r2/2+o(1).
It follows that the centered prime-only statistic has the
same boundedness and polynomial-growth criteria as T_c.

In fact the whole King weight perturbation of T_prime,c
tends to zero: on the local window its absolute sum is
bounded by C x^(-5/2) sum_(p<=x) log p=O(x^(-3/2)).
Thus these local asymptotics preserve the exact undeformed
arithmetic obstruction as well as the King-weighted one.
They are not consequences of the King transcendence-degree
conclusion. Source for the classical fixed AP prime theorem:
https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/corollaries-chapter.html
(Theorem 6.1.1); the above weighted-window calculation is given here.

## Li_41 -- unconditional conductor average and fixed-conductor gap

Apply the classical multiplicative large sieve to the same
compact window, now for all primitive characters of conductor
2<=q<=Q. For such primitive characters r=0, so no artificial
principal correction enters this average. The sequence
 a_n=Lambda(n) W_c(n)n^(-1/2)B(t-log n)
is independent of chi and supported in [exp(t-3),exp(t)].
The elementary Chebyshev estimate and bounded window imply
 sum_n |a_n|^2 <= C(1+t).
The sharp large sieve gives
 sum_(2<=q<=Q) q/phi(q) sum_(chi mod q)^* |T_(chi,c)(t)|^2
         <= C (Q^2+exp(t))(1+t).
See Bombieri--Davenport multiplicative large sieve, e.g.
https://kskedlaya.org/ant/chap-largesieve2.html
Theorem 16.2. The conductor-one term may be omitted by positivity.
The same result holds for the prime-only statistic by restricting
the coefficients to primes. Constants are absolute for the fixed
window and all admissible King codes.

Integrate on 0<=t<=T to obtain
 sum_(2<=q<=Q) q/phi(q) sum_chi^*
     integral_0^T |T_(chi,c)(t)|^2 dt
       <= C [Q^2(1+T)^2+exp(T)(1+T)].
Also applying the same sieve directly to the Li_34 Riesz sums
for each x, with coefficients Lambda(n)W_c(n)(1-n/x)^2,
gives the identical integrated upper bound for
 sum_(2<=q<=Q) (q/phi(q)) sum_chi^* Q_(chi,c)(X),
with T=log X. Here the coefficient square sum is
O(x(1+log x)) and the energy integration weight is x^(-2).

After division by Q^2 these bounds are at polynomial
logarithmic scale in the range Q>=exp(T/2). The number of
primitive characters of conductor <=Q is asymptotic to
 Q^2/(2 zeta(2)^2), by the convolution formula
 phi^*=mu*mu*id and elementary summation; thus Q^2 is also
the correct order of the number of characters. This improves
the q>X orthogonality range of Li_36 to an aggregate family
through roughly sqrt(X). It is not a bound for one particular
character, nor for the principal conductor-one object.

For fixed q, the compact-window law can equivalently be posed
as one variance over all reduced residue classes. Let
 V_a(t)=sum_(p=a mod q) (log p) W_c(p)/sqrt(p) B(t-log p)
        -(1/phi(q)) integral_0^infty exp(v/2) B(t-v) dv,
for unit a. Finite character orthogonality gives
 sum_a |V_a(t)|^2 =
   (1/phi(q)) sum_(chi mod q) |T_prime,chi,c^(q)(t)|^2
with the principal correction in the principal Fourier component.
Each imprimitive chi differs from its primitive inducer only at
the finitely many primes dividing q; these eventually leave
the compact window. The principal correction agrees. By
Li_39--Li_40, the exact fixed-modulus criterion is
 GRH for all primitive characters with conductor dividing q
  iff sup_(t>=0) sum_a |V_a(t)|^2<infinity
  iff sum_a |V_a(t)|^2=O_q((1+t)^M) for some finite M.
This is a new local form of the same open fixed-modulus bound.
No conductor average with Q growing with exp(t) controls
that fixed family. Lifting a fixed character to higher moduli
does not make the lifted character primitive, and the large
sieve cannot be applied as if those lifts were independent.

## Remaining frontier and completion signal

The precise direct arithmetic obligation in the Dirichlet sector is
 KINGS_URH_FIXED_COMPACT_PRIME_WINDOW:
 for every fixed primitive chi, including conductor one,
 the explicitly centered T_prime,chi,c(t) has at most
 polynomial growth in logarithmic time t.

Any such estimate implies its actual GRH, and under GRH the
stronger boundedness is automatic. The proof uses a single
compact B-spline whose Laplace multiplier has no zeros in
the open positive half-plane. The unconditional prime-power
reduction, high-frequency tail estimate and larger conductor
average do not supply this fixed-character bound.

KINGS_URH_LOCAL_PRIME_WINDOW_CHAIN_PREPARED_B_TIER is the
scope-limited construction signal, not proof closure.
Universal analytic coverage, appropriate log-derivative data
for non-Dirichlet objects and their window bounds remain open.
No Lean source, compiler assignment, local Lean/Lake/kernel
audit, request submission, polling, native pass, final
certification, database admission or binary publication.

## Successor fixed-band chain

[Li_42–Li_46](URH_FIXED_BAND.md) uses the shared Fourier kernel and derives tapered spectral transport, a fixed-frequency-band zero-abscissa criterion, unconditional high-frequency and conductor-horizon estimates, and the remaining fixed-character arithmetic frontier. Universal RH is not proved.
