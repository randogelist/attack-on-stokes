# KINGS_LINKS_URH_FIXED_BAND

Branch: main. B-Tier analytical continuation; not native-verified.
Donors: Li_32--Li_36, 3b3c0766d28f284b5d87ca26a98fedd379c300a4;
shared Li_37--Li_41 local-window source, 400af47a07b533baaf7e35712ca40517ca33a30c.
Publication base: 400af47a07b533baaf7e35712ca40517ca33a30c.
Provider observed: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Patch notes read; no pin adoption, execution, or change of project goal.
This extension preserves the concurrent Li_37--Li_41 register rather
than replacing its identities.

## Scope

Retain Li_27--Li_36: actual normalized L-series with log derivative
coefficients lambda(n) absolutely convergent against n^(-s) for Re(s)>1;
nonzero entire completion F of order <=1, exact nontrivial-zero readout
in the critical strip and reflected zero symmetry; corrected meromorphic
identity E_c(s)=C(s)+Phi_c(s)-F'(s)/F(s) on Re(s)>1/2, with C holomorphic
and Phi_c the bounded King perturbation. Use Li_28 analytic growth
hypotheses; use the additional Li_32 completion extension for the sharp
logarithmic forward bound. The literal universal carrier still needs
exact analytic coverage of each object. In the primitive Dirichlet sector
lambda(n)=Lambda(n)chi(n), r=1 for conductor-one principal, 0 otherwise.
Set beta=max(1/2,sup Re rho), delta=beta-1/2 (beta=1/2 if no zeros).
Fix the original admissible King code c, 1<=W_c(n)<=2,
0<=W_c(n)-1<=n^(-2), and S_c(x), E_c(s), Q_c(X) from Li_28/Li_33:
    Q_c(X)=integral_1^X |S_c(x)|^2 x^(-2) dx.

Reuse the shared Li_37--Li_38 Fourier kernel and causal operator:
    g_c(t)=e^(-t/2) S_c(e^t) for t>=0, zero for t<0;
    mu_c=sum_(n>=2) lambda(n)W_c(n)n^(-1/2) delta_(log n)
              -r 1_(t>=0)e^(t/2)dt;
    g_c=k*mu_c, k(t)=1_(t>=0)e^(-t/2)(1-e^(-t))^2;
    L=(D+1/2)(D+3/2)(D+5/2), Lk=2 delta_0, Lg_c=2 mu_c;
    Wspec=|hat k|^2=4/[(xi^2+1/4)(xi^2+9/4)(xi^2+25/4)].
Use hat f(xi)=integral f(t)e^(-i xi t)dt.
The first two weak derivatives of k and k itself are integrable.
These shared identities are not re-registered or claimed verified.

## Li_42 -- finite tapered spectral energy

Fix smooth eta:R->[0,1], eta=1 on (-infinity,0], eta=0 on [1,infinity).
Let T=log X>=0, eta_T(t)=eta(t-T), mu_T=eta_T mu_c, g_T=k*mu_T.
This finite measure is supported on [0,T+1], g_T is L2, and
g_T=g_c on t<=T by causality. Its Fourier transform is hat k
times the finite centered polynomial
    D_(c,X)(xi)
      =sum_(n>=2) lambda(n)W_c(n)n^(-1/2-i xi)eta(log(n/X))
         -r integral_1^infinity u^(-1/2-i xi)eta(log(u/X))du.
Plancherel gives
    F_c(X)=||g_T||_2^2=(1/(2 pi))integral_R Wspec |D_(c,X)|^2 dxi.
Both input terms stop at eX.
The identity L(eta_T g_c)=eta_T Lg_c+[L,eta_T]g_c implies, by
convolution with k/2,
    g_T=eta_T g_c-(1/2)k*([L,eta_T]g_c).
The commutator terms are f D^j g_c with f a derivative of eta_T,
j<=2, supported in [T,T+1]. Rewrite by the product rule as
    f D^j g_c=sum_(i=0)^j (-1)^(j-i) binom(j,i)D^i(f^(j-i)g_c).
Move derivatives onto k in the convolution. Young's inequality and
the uniform L-infinity bounds on the taper derivatives give a bound
C_eta||g_c||_(L2([T,T+1])) for the correction. It is supported in
[T,infinity); so is the tail of eta_T g_c. Consequently
    Q_c(X)<=F_c(X)<=Q_c(X)+C_eta[Q_c(eX)-Q_c(X)].
This transports all polylogarithmic bounds both ways. Under RH in
the Li_32 scope, g_c is bounded, and F_c(X)=Q_c(X)+O_L(1), so the
exact logarithmic mean-square constant of Li_33 is preserved.
The taper eliminates the uncontrolled unsmoothed endpoint terms
of the sharp finite truncation in shared Li_37.

## Li_43 -- exact zero-abscissa exponent on ANY fixed bounded band

For a fixed bounded interval J=[u,v], u<v, put
    B_(c,J)(X)=integral_J |D_(c,X)(xi)|^2 dxi.
The multiplier Wspec has a positive minimum on J. Li_42 and Li_28
give limsup log(1+B)/log X <= 2delta, since
Q_c(eX)=O_L,epsilon(X^(2delta+2epsilon)) for every epsilon>0.

Conversely, suppose B=O(X^(2alpha)) for alpha>=0. The Bochner Laplace
integral
    H(z)(xi)=integral_0^infinity e^(-zT)D_(c,e^T)(xi)dT
defines an L2(J)-valued holomorphic function on Re z>alpha by
local uniform exponential domination. Define
    A(z)=integral_(-infinity)^1 e^(zv)eta(v)dv
        =1/z+integral_0^1 e^(zv)eta(v)dv
on Re z>0; A is nonzero as an analytic function because it is
positive for real z>0. For t>=0 a change of variables gives
    integral_0^infinity e^(-zT)eta(t-T)dT
      =e^(-zt)A(z)
       -1_(t<1)e^(-zt)integral_t^1 e^(zv)eta(v)dv.
Integrating the second term against e^(-i xi t)dmu_c(t) gives
an entire compact-integral correction R(z,xi), with values in L2(J).
Absolute Fubini gives H+R=A(z)E_c(1/2+z+i xi) for
Re z>max(alpha,1/2). To continue through possible zeros, multiply
by the actual completion, putting s=1/2+z+i xi and C_c=C+Phi_c:
    F(s)[H(z)(xi)+R(z,xi)]=A(z)[C_c(s)F(s)-F'(s)].
Each side is holomorphic with values in L2(J) on Re z>alpha
(the multiplier functions are bounded on compact z sets times J).
The vector-valued identity theorem therefore extends the equality.

For a zero rho=b+i gamma with b>1/2+alpha choose xi_0 in the
interior of J so that z_0=b-1/2+i(gamma-xi_0) has A(z_0)!=0.
This is possible since zeros of A are isolated. At that z_0,
divide the multiplied equality almost everywhere near xi_0.
The local logarithmic derivative at the isolated zero of
multiplicity m_rho gives
    H(z_0)(xi)+R(z_0,xi)=-A(z_0)m_rho/[i(xi-xi_0)]+O(1).
This contradicts local square integrability. Thus beta<=1/2+alpha.
If the nonnegative limsup exponent were smaller than 2delta,
choose alpha strictly between half that exponent and delta,
contradicting this bound. Hence
    limsup_(X->infinity) log(1+B_(c,J)(X))/log X=2delta.
The imaginary part of z shifts even distant zero ordinates to the
fixed band. No all-cutoff lower bound or attained rightmost zero
is asserted. In the Li_32 scope, Li_42 gives the exact equivalence
    RH_L iff B_(c,J)(X)=O_L,J,eta(1+log X)
         iff B=O((1+log X)^k) for some finite k>=0
         iff limsup exponent=0.
The same fixed J=[-1,1] works for all objects with the appropriate
coverage. In the broader Li_28 scope use the exponent criterion.
The original King perturbation changes D by a uniformly bounded
amount, at most sum |lambda(n)|n^(-5/2); hence its effect on the
square root of B is O_L,J(1).
This fixed frequency interval differs from Li_39's compact
multiplicative prime window: neither criterion asserts a proof
of the actual arithmetic estimate.

## Li_44 -- unconditional full-prefix high-frequency tail

Here restrict to primitive Dirichlet data. Write the discrete
polynomial as sum_(n<=eX) b_n n^(-i xi).
Chebyshev's bound sum_(n<=Y)Lambda(n)=O(Y) and partial summation
give sum |b_n|^2 << (1+log X)^2 and sum n|b_n|^2 << X(1+log X),
uniformly over characters and King codes. The classical weighted
Montgomery--Vaughan mean-value theorem bounds its square integral
on an interval of length H by
    << H sum |b_n|^2 + sum n|b_n|^2.
Translate the interval by rotating coefficients. Sum dyadic annuli
using Wspec<<|xi|^(-6). For the principal term use integration
by parts in t of integral_0^(T+1)e^(t/2)eta(t-T)e^(-i xi t)dt
to bound its modulus by C_eta sqrt(X)/(1+|xi|).
Combining gives
    integral_(|xi|>H) Wspec |D|^2 dxi
       <<_eta (1+log X)^2/H^5 + X(1+log X)/H^6 + X/H^7.
At H=X^(1/6), X>=2, the tail is O_eta(1+log X), unconditionally.
External classical input: Montgomery--Vaughan, Hilbert's inequality,
J. London Math. Soc. (2) 8 (1974), 73--82; Iwaniec--Kowalski,
Analytic Number Theory, Ch. 9. This extends the shared local
tail estimate to the tapered full-prefix polynomial. It does
not control the fixed band.

## Li_45 -- sharpened conductor horizon and simultaneous good-family bound

Let M>=3 and C(M) consist of all primitive characters of conductor
M<q<=2M. They are nonprincipal. Shared Li_41 supplies the weighted
large-sieve integrated bound. Restrict its nonnegative terms to
this dyadic conductor block and drop q/phi(q)>=1. Thus
    sum_(chi in C(M)) Q_(chi,c)(X)
       << M^2(1+log X)^2+X(1+log X).
By Mobius inversion phi^*=mu*mu*id under Dirichlet convolution.
Summing gives sum_(q<=Y)phi^*(q)=Y^2/(2 zeta(2)^2)
+O(Y(1+log Y)^2): use |(mu*mu)(d)|<=tau(d), sum tau(d)/d
=O(log^2(2Y)), and the absolutely convergent main series.
Hence |C(M)| asymp M^2 and the average is
    << (1+log X)^2+X(1+log X)/M^2.
In particular it is O((1+log X)^2) simultaneously for every
2<=X<=X_M=M^2 log(2M), since X/(1+log X) increases with X.
This adds the logarithmic horizon gain and a dyadic-conductor
version to the shared estimate.
The classical source is Bombieri--Davenport multiplicative
large sieve; see Kedlaya, Analytic Number Theory notes, Theorem 16.2,
https://kskedlaya.org/ant/chap-largesieve2.html .

For a density-one simultaneous bound, apply the average first
to W=1 (the undeformed sequence, not a purported admissible code).
Every King energy norm differs from this norm by at most
sum Lambda(n)/n^2, uniformly over chi, X, c by Li_33.
Use the grid 2,e,e^2,e^4,...,X_M, with entries beyond X_M omitted.
There are O(1+log log(3M)) cutoffs, adjacent logarithms comparable.
Markov's inequality and the union bound followed by monotonicity
of Q give, outside a fraction O(1/(1+log log(3M))) of C(M),
    Q_(chi,c)(X) << (1+log log(3M))^2(1+log X)^2
for all 2<=X<=X_M and all admissible c. The exceptional set is
chosen using the undeformed energies. Li_42 transfers the bound
to the tapered energy and fixed-band integral when eX<=X_M.
This is finite-horizon, varying-conductor control, not a
fixed-character asymptotic or proof of GRH.

## Li_46 -- diagnostic limitation of magnitude-only estimates

Choose a fixed real nonprincipal primitive quadratic chi_* and
b0 in (1/2,1). Consider two diagnostic weights
    lambda_+(n)=Lambda(n)(1+n^(b0-1)chi_*(n)),
    lambda_-(n)=Lambda(n)(1-n^(b0-1)chi_*(n)).
They are nonnegative, bounded by 2Lambda, supported on prime
powers, with vanishing relative perturbations. They are NOT
asserted to be the log derivatives of admissible L-functions.
Twist by characters as before, with unchanged principal centering.
For every fixed chi the added summatory error is O(X^b0) by
Chebyshev, absorbed by the classical fixed-character PNT error
O(X exp(-k sqrt(log X))). The diagonal changes by O(1) since
sum Lambda(n)^2 n^(b0-2)<infinity. The same magnitude bounds
give Li_44 and Li_45 estimates for both diagnostic models.

At chi_* the two smoothed discrepancies differ by
    S_+(x)-S_-(x)
       =2 sum_(n<=x) Lambda(n)|chi_*(n)|^2 n^(b0-1) W_c(n)(1-n/x)^2
       ~2 B(b0,3) x^b0,
where B(b0,3)=2/[b0(b0+1)(b0+2)]. The PNT after omitting
the finitely many conductor primes gives the weighted
summatory asymptotic x^b0/b0, and partial summation with the
Riesz kernel gives the beta integral; the King correction is
bounded. Therefore the difference energy is asymptotic to
    4 B(b0,3)^2 X^(2b0-1)/(2b0-1).
The triangle inequality forces at least one of the two models
to have a positive power-growth limsup for its critical energy.
For all sufficiently large X the larger of the two norms is
at least half the difference norm. Thus PNT, diagonal and
averaged estimates alone cannot establish fixed-character
critical energy for arbitrary such weights. This is a
diagnostic obstruction, NOT a counterexample to RH/GRH,
nor a claim that the actual Euler-product structure cannot
supply an additional estimate.

## Remaining frontier and completion signal

KINGS_URH_FIXED_BAND_CRITICAL_ENERGY: for every fixed primitive
chi, J=[-1,1], establish B_(chi,c,J)(X)=O_chi(1+log X), or any
fixed polylogarithmic bound, or exponent zero. By Li_43 this
is equivalent to GRH_chi, with the original analytic hypotheses.
No fixed-character bound at this scale is proved. URH also
requires exact analytic coverage of all intended L-objects and
their corresponding coefficient estimates.

KINGS_URH_FIXED_BAND_CHAIN_STRENGTHENED_B_TIER is the limited
paper-construction signal. No Lean compilation, local kernel
audit, compiler assignment, request, polling, final certification,
database admission or binary publication.

## Successor actual-arithmetic chain

[Li_47–Li_52](URH_CENTERED_VAUGHAN.md) uses the genuine Mobius–Mangoldt convolution and a two-moment finite normalization to remove Type I and higher prime powers, including exact principal centering. The fixed-character long-prime bilinear bound remains open. Universal RH is not proved.
