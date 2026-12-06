# ζ(7) cofinality attempt: exact arithmetic and a failed selector redesign

Date: 2026-12-06. Branch: main. Target: B-Tier.

## Result and scope

**The requested cofinal witness theorem has not been proved.** This note records an actual arithmetic attack on it and a proved obstruction for one explicitly different family. It adds no assumed witness supply and does not promote the existing conditional equivalences.

The original sparse construction and its previously derived sufficient small-prime budget are the objects recorded in `ZETA7_COLLISION_MINORS_AND_ENERGY.txt`, published at commit `bab9a5cd09f051f61a2320f48061e747128b1f1b` of `randogelist/attack-on-stokes`. The budget itself remains unproved. The conclusions here are:

1. For the original selector, the raw filter-prime leading-coefficient cost is
   \[
   \sum_{p\mid q_K}v_p(\operatorname{lc}\Delta_K)\log p
   =\frac{333}{800}K^2\log\log K+O(K^2).
   \]
   This is a raw cost, before subtracting determinant content. It does **not** prove divergence of the actual denominator cost.
2. The exact fixed divisor of the sparse numerator is computed below. At every filter prime it has exponent zero. Consequently the dense numerator's factorial-saving argument cannot be transplanted at those primes. A generic ζ(7) pole-clearing lemma does transfer, and its proof is included.
3. An explicitly fixed finite toy has actual determinant-level noncancellation:
   \[
   \gamma_{13}(\Delta)=-13,\qquad v_{13}(\operatorname{lc}\Delta)=2268,
   \qquad c_{13}=2281.
   \]
   Its externally chosen selector is not the original selector at that index.
4. A concrete redesign replaces the sparse repeated zeros by dense zeros and retains only poles divisible by one growing prime. For the stated parameters, its primitive integer-normalized values satisfy
   \[
   \liminf_{K\to\infty}\frac{\log Q_K(\zeta(7))}{K h_K}>\frac{79}{185}>0.
   \]
   They tend to positive infinity. This rules out that redesign as a source of values tending to zero at those parameters, including after any improvement in its small-prime estimates.

These are paper derivations with independent algebraic review. The finite residue calculation was also checked in exact rational arithmetic. None has been checked by Lean in this work batch. No native compiler request was submitted, no unused native worker was identified or registered, and no CI state was polled. The available GitHub connector rejected the runner-inventory endpoint; the direct native inspector remains disconnected. No local Lean, Lake, kernel audit, hashing, or fallback execution was used.

The outstanding mathematical issue for the original construction is actual determinant content at the filter primes. Its raw leading coefficient, the fixed divisor of its numerator, and one finite toy do not determine that content asymptotically. In particular, proving a large denominator for an independently labelled multivariate pole coefficient would still require a noncancellation argument after all pole variables are replaced by the common variable X.

## I. Original selector: raw cost, fixed divisor, and the pole bound

Intermediate mathematical review, 2026-12-06. These are paper derivations and static source comparisons. No Lean execution, kernel audit, hashing, or CI observation is involved.

### 1. Exact objects and the quantity being estimated

Fix \(\beta=3/40\), \(\lambda=1-\beta=37/40\), and let \(K\) tend to infinity through positive integers. Write

\[
T=\lfloor\sqrt{\log K}\rfloor,\quad
q=\prod_{11<p\le T}p,\quad
N=\lfloor\beta K\rfloor,\quad L=K-N,
\]
\[
A=\{q,2q,\ldots,Mq\},\quad M=\lfloor N/q\rfloor,
\quad r=6q,\quad d_W=rM,
\]
\[
J=\{j:N<j\le K,\ \gcd(j,q)>1\}.
\]

The retained leading-coefficient identity is

\[
\Lambda_K:=|\operatorname{lc}\Delta_K|
=\prod_{j\in J}j^6\prod_{a\in A,j\in J}(j^2-a^2)^r.
\]

We estimate only

\[
R_K=\sum_{p\mid q}v_p(\Lambda_K)\log p.
\]

This is not the denominator cost of the monic polynomial. That actual cost is
\(\sum_{p\mid q}c_K(p)\log p=R_K-\sum_{p\mid q}\gamma_p(\Delta_K)\log p\), where \(\gamma_p\) is the minimum coefficient valuation.

### 2. A uniform interval-valuation lemma

Suppose \(I=\{u+1,\ldots,u+L\}\subseteq\{1,\ldots,2K\}\), and put \(H_p=\lfloor\log_p(2K)\rfloor\). Counting the multiples of each \(p^a\) gives

\[
\sum_{m\in I}v_p(m)
=\sum_{a=1}^{H_p}\left(\left\lfloor\frac{u+L}{p^a}\right\rfloor-\left\lfloor\frac u{p^a}\right\rfloor\right).
\]

Each parenthesis differs from \(L/p^a\) by less than one. The omitted geometric tail is
\[
L\sum_{a>H_p}p^{-a}=\frac{L}{p^{H_p}(p-1)}<\frac{Lp}{2K(p-1)}\le1
\]
because \(L\le K\). Therefore, uniformly in the interval and the prime,

\[
\left|\sum_{m\in I}v_p(m)-\frac L{p-1}\right|\le H_p+1. \tag{1}
\]

### 3. Exact reduction at a filter prime

Fix \(p\mid q\). Every \(a\in A\) is divisible by \(p\). Hence
\[
p\mid(j^2-a^2)\quad\Longleftrightarrow\quad p\mid j.
\]
Every \(j\) in \((N,K]\) divisible by \(p\) belongs to \(J\). Consequently the valuation sums over \(J\) may be replaced exactly by sums over the full interval \((N,K]\): omitted indices contribute zero.

For a fixed \(a\in A\), split
\[
v_p(j^2-a^2)=v_p(j-a)+v_p(j+a).
\]
The two shifted intervals have length \(L\), consist of positive integers, and lie in \([1,2K]\). Applying (1) to these intervals and to \((N,K]\) gives the explicit estimate

\[
\boxed{\left|v_p(\Lambda_K)-\frac{(2d_W+6)L}{p-1}\right|
\le (2d_W+6)(H_p+1).} \tag{2}
\]

This estimate is uniform over all the growing filter primes and all the growing sets \(A,J\).

Put \(S_1(T)=\sum_{11<p\le T}\log p/(p-1)\). Since \(d_W\le6\beta K\), multiplying (2) by \(\log p\) and summing yields

\[
\boxed{|R_K-(2d_W+6)L S_1(T)|
\le(12\beta K+6)\pi(T)\log(2KT).} \tag{3}
\]

Here it is enough to use \(\pi(T)\le T\); thus the error is \(O(K(\log K)^{3/2})=o(K^2)\).

Also \(0\le\beta K-qM<q\) and \(0\le L-\lambda K<1\). In particular
\[
|(2d_W+6)L-12\beta\lambda K^2|\le24K(q+1).
\]
Combining this with (3), one convenient explicit uniform error bound is

\[
\boxed{|R_K-12\beta\lambda K^2S_1(T)|
\le24K(q+1)S_1(T)+(12\beta K+6)\pi(T)\log(2KT).} \tag{4}
\]

No prime number theorem is needed to show that the right side is \(o(K^2)\):
\[
\log q\le T\log T=o(\log K),\qquad q=K^{o(1)},
\]
and the elementary bound \(S_1(T)=O(\log T)\) suffices.

### 4. The elementary prime sum and the coefficient

For completeness, \(S_1(T)=\log T+O(1)\) follows from elementary factorial estimates. Let
\[
\psi(n)=\sum_{p^a\le n}\log p,
\qquad B(n)=\sum_{p^a\le n}\frac{\log p}{p^a}.
\]
The binomial coefficient bound
\(\psi(2m)-\psi(m)\le\log\binom{2m}{m}\le2m\log2\), summed over dyadic intervals, gives \(\psi(n)\le4n\log2\).
The exact factorial identity gives
\[
0\le nB(n)-\log(n!)\le\psi(n).
\]
The inequalities \(n\log n-n+1\le\log(n!)\le n\log n\) therefore imply \(B(n)=\log n+O(1)\). Higher prime powers contribute a bounded amount because
\[
\sum_p\sum_{a\ge2}\frac{\log p}{p^a}
=\sum_p\frac{\log p}{p(p-1)}<\infty.
\]
Replacing \(1/p\) by \(1/(p-1)\) changes the sum by another bounded amount, and removing the primes at most 11 changes it by a constant. This proves the claimed elementary prime-sum estimate.

Now \(\log T=\tfrac12\log\log K+o(1)\). Equation (4) consequently gives the stronger equality

\[
\boxed{R_K=6\beta\lambda K^2\log\log K+O(K^2)
=\frac{333}{800}K^2\log\log K+O(K^2).} \tag{5}
\]

In particular \(R_K=(333/800+o(1))K^2\log\log K\). This remains strictly a raw leading-coefficient result. It does not show divergence of the actual \(c_K(p)\), because determinant content is subtracted from it.

### 5. The algebraic ζ7 pullback

Let \(\mathcal B\) be the rational linear functional \(\mathcal B(z^m)=B_m\), and define
\[
\tau_7(P)=\frac1{720}\mathcal B(P^{(5)}).
\]
For a rational function with simple integer poles, use its unique polynomial-plus-partial-fraction decomposition and define
\[
\tau_{7,X}\left(P(z)+\sum_r\frac{a_r}{z-r}\right)
=\tau_7(P)+\sum_r a_r\bigl(H_{\delta(r)}^{(7)}-X\bigr),
\quad
\delta(r)=\begin{cases}r,&r\ge0,\\-r-1,&r<0.\end{cases}
\]
This is an algebraic functional; no ordinary Volkenborn integral through a pole is asserted.

On monomials,
\[
\tau_7(z^7(-z^2)^e)
=(-1)^eB_{2e+2}\frac{(2e+7)!}{720(2e+2)!}.
\]
For the pole basis, the exact decomposition
\[
\frac{z^7}{j^2-z^2}
=-z^5-j^2z^3-j^4z
-\frac{j^6}{2}\left(\frac1{z-j}+\frac1{z+j}\right)
\]
gives
\[
\tau_{7,X}\left(\frac{z^7}{j^2-z^2}\right)
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16.
\]
Thus \(\mu_{7,X}(R)=\tau_{7,X}(z^7R(-z^2))\) on precisely the polynomial and simple-pole space used by the actual determinant.

### 6. Generic ζ7 pole bound

Let \(K\ge1\), let \(D\ge2K\), and let \(A\in\mathbb Q[z]\) satisfy \(\deg A\le D\) and \(v_p(A(m))\ge0\) for every integer \(m\). Put \(\Lambda=\lfloor\log_p(D+1)\rfloor\). Then

\[
\boxed{v_p^G\left[\tau_{7,X}\left(
\frac{(K!)^2 A(z)}{\prod_{0<|r|\le K}(z-r)}\right)\right]
\ge-8\Lambda-v_p(720).} \tag{6}
\]

Proof. Write the rational function as \(P+\sum_r a_r/(z-r)\). At \(r=\pm j\), the residue factor is, up to sign,
\[
\frac{(K!)^2}{\prod_{s\ne r}(r-s)}
=\pm j\,\frac{\binom{2K}{K+j}}{\binom{2K}{K}}.
\]
Kummer's elementary carry bound \(v_p\binom nk\le\lfloor\log_p n\rfloor\) gives \(v_p(a_r)\ge-\Lambda\).

On the consecutive window \(m=K+1,\ldots,D-K+1\),
\[
\prod_{0<|r|\le K}(m-r)
=(K!)^2\binom{m-1}{K}\binom{m+K}{K}.
\]
Hence both the original rational value and every subtracted residue term have valuation at least \(-2\Lambda\). Thus \(v_p(P(m))\ge-2\Lambda\) on a window of \(D-2K+1\) integers. Since \(\deg P\le D-2K\), Newton interpolation in the shifted binomial basis extends that bound to all integers.

In the binomial basis,
\[
\frac d{dz}\binom zm
=\sum_{a=1}^m\frac{(-1)^{a-1}}a\binom z{m-a},
\qquad
\mathcal B\binom zm=\frac{(-1)^m}{m+1}.
\]
Five derivatives and \(\mathcal B\) lose at most \(6\Lambda\), so \(v_p(\tau_7(P))\ge-8\Lambda-v_p(720)\).
Also \(v_p(H_{\delta(r)}^{(7)})\ge-7\Lambda\), so each pole term has Gauss valuation at least \(-8\Lambda\). The ultrametric inequality proves (6).

### 7. Transfer to the sparse determinant and its exact limitation

The dense-pole requirement in (6) does not obstruct sparse \(J\). Put \(E=D_K/D_J\in\mathbb Z[t]\). Then
\[
\frac{W f_i f_j}{D_J}=\frac{W E f_i f_j}{D_K},
\]
and every artificially added pole has zero residue.

The integer-valued numerator hypothesis is substantive. For the actual sparse \(W\), its exact fixed divisor on negative integer squares is
\[
\boxed{\gcd_{z\in\mathbb Z} W(-z^2)
=\prod_{p\nmid q}p^{2r v_p(M!)}.} \tag{7}
\]
If \(p\nmid q\), residue counting gives at least \(v_p(M!)\) for each of \(\prod_{m=1}^M(qm-z)\) and \(\prod_{m=1}^M(qm+z)\), with equality for the combined product at \(z=0\). If \(p\mid q\), the value at \(z=1\) is a unit. Thus the factorial saving from this numerator exists off the filter primes and is exactly absent at filter primes. This is a failure of that entrywise normalization mechanism, not a proof that determinant-level cancellation is impossible.

### Pinned primary source comparison

Repository: `mo271/Zeta5`, commit `7fe736760f4b96bfdb4334b68e3b3124ecbe10b0`.

- [SmallPrimeTau.lean](https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Arith/SmallPrimeTau.lean): `crude_tauX`, residue/window proof for ζ5.
- [TauBound.lean](https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Arith/TauBound.lean): `BinRep.derivative`, `BinRep.Lb`, `tau_bound`.
- [Pullback.lean](https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Arith/Pullback.lean): algebraic `μX_eq_tauX`.
- [SmallPrimeF.lean](https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Arith/SmallPrimeF.lean): `VG_D_eval` and `hAint`, the dense numerator's factorial saving.

The ζ7 generalizations above are paper derivations from the displayed formulas, not claims that those Lean files already formalize ζ7.

## II. Exact finite determinant noncancellation

Status: on-paper finite arithmetic, independently checked algebraically.
No Lean, Lake, kernel execution, numerical determinant, hashing, or CI use.
This example fixes q=13 externally. It is NOT the original q_K selector
at K=182 and does not disprove the original cofinal small-prime condition.

### 1. Exact Objects

Use the project's actual zeta(7) rational moment functional:

    mu_poly(t^e)=(-1)^e B_(2e+2)
               (2e+3)(2e+4)(2e+5)(2e+6)(2e+7)/720,

    mu_X(1/(t+j^2))=j^6(X-H_j^(7))+1/(2j)-1/6.

Set p=13, K=182, beta=3/40 and q=13 externally. Then

    A={13}, r=6q=78, W(t)=(t+169)^78, d=78,
    J={26,39,...,182}={13u:2<=u<=14}, h=13,
    D(t)=product_(j in J)(t+j^2),
    G(X)_(i,l)=mu_X(W(t)t^(i+l)/D(t)), 0<=i,l<=12,
    Delta(X)=det G(X), Fmon=Delta/lc(Delta).

All a in A are strictly below every j in J, so the usual leading
coefficient formula applies and is nonzero. We prove exactly

    gamma_13(Delta)=-13,
    v_13(lc Delta)=2268,
    c_13=-gamma_13(Fmon)=2281.

### 2. Polynomial Quotients Modulo 13^2

For 0<=n<=24, let

    Q_n(t)=quo(W(t)t^n,D(t)).

The division is monic over Z. Since every j in J is divisible by 13,

    W(t)=t^78 mod169,       D(t)=t^13 mod169.

Reduction commutes with monic division, so

    Q_n(t)=t^(65+n)+169 S_n(t),       S_n in Z[t].

Von Staudt--Clausen gives v_13(B_m)>=-1. The factor 720 is a 13-unit,
so every polynomial moment has valuation at least -1. Consequently

    v_13(mu_poly(169 S_n))>=1,

and the quotient correction vanishes modulo13 after multiplication by13.

### 3. All Pole Contributions Are Integral With A Large Margin

Write j=13u, with 2<=u<=14. Then

    W(-j^2)=13^156 (1-u^2)^78,
    v_13(W(-j^2))>=156.

Also

    D'(-j^2)=product_(v in {2,...,14}, v!=u) 13^2(v^2-u^2).

The set {2,...,14} contains every residue modulo13 exactly once.
If u is nonzero modulo13, exactly one other v has v=-u mod13.
Every nonzero v-u and v+u has absolute value below169; the relevant
multiple of13 therefore has valuation exactly1. Thus

    v_13(D'(-j^2))=25 if u!=13, and =24 if u=13.

Since j<=182<13^3, each summand in H_j^(7) has valuation at least-14.
Moreover 1<=v_13(j)<=2. It follows coefficientwise that

    gamma_13(j^6(X-H_j^(7))+1/(2j)-1/6)>=-8.

Indeed the X coefficient has valuation at least6; the harmonic term
has valuation at least6-14=-8; and 1/(2j) has valuation at least-2.
The residue term for W t^n/D therefore has Gauss valuation at least

    156-25-8=123.

The factor (-j^2)^n only raises this bound. Hence all pole terms vanish
modulo13 after multiplication by13, uniformly as polynomials in X.

### 4. The Reduced Hankel Matrix Is Invertible

Let a_n be the reduction of 13 mu_poly(t^(65+n)) modulo13.
For e=65+n, von Staudt--Clausen gives

    13 B_(2e+2)=-1 mod13 when 12 divides 2e+2,
    13 B_(2e+2)=0 mod13 otherwise.

Thus only n=0,6,12,18,24 can contribute. In each of these cases e is
odd, so the Bernoulli sign and (-1)^e cancel. The remaining factors
(2e+3)...(2e+7)/720 give respectively

    a_0=10, a_6=1, a_12=11, a_18=0, a_24=0  in F_13.

For example, at e=77 the five factors are 1,2,3,4,5 modulo13,
so the residue is 120/720=1/6=11. At e=83 and89 the five-factor
product contains a multiple of13.

Sections2--3 show, as a polynomial matrix over F_13[X],

    13 G(X) mod13 = (a_(i+l))_(0<=i,l<=12).

Every a_n with n>12 is zero, while a_12=11. This matrix is
anti-triangular with all anti-diagonal entries11. Its determinant is

    (-1)^(13*12/2) 11^13 = 11 mod13,

which is nonzero. Therefore

    13^13 Delta(X)=11 mod13

as an identity of 13-integral polynomials modulo13, that is, in
Z_(13)[X] reduced to F_13[X]. Every entry of G
already had Gauss valuation at least-1, and its constant determinant
attains this bound. Hence gamma_13(Delta)=-13 exactly.

### 5. Exact Leading-Coefficient Valuation

The absolute leading coefficient is

    product_(j in J) j^6 * product_(j in J)(j^2-13^2)^78.

For j=13u, 2<=u<=14, the sum of v_13(j) is13+1=14,
because u=13 is the only further multiple of13. Also

    sum_(u=2)^14 v_13(j^2-13^2)
    =26+sum_(u=2)^14 v_13(u^2-1)
    =26+2=28.

The two extra factors occur at u=12 and14, and each has valuation1.
Consequently

    v_13(lc Delta)=6*14+78*28=2268,
    c_13=v_13(lc Delta)-gamma_13(Delta)=2268+13=2281.

### 6. Scope

This calculation proves genuine determinant-level noncancellation for
the displayed finite sparse construction. In particular, its negative
Gauss valuation is not inferred merely from one matrix entry.

It does not show that c_K(13) has quadratic growth along the original
q_K sequence. Here q=13 is an external parameter; the original rule
q_K=product_(11<p<=floor(sqrt(log K)))p does not give13 at K=182.
It supplies neither an asymptotic obstruction nor cofinal witnesses for
the published small-prime budget.

## III. A concrete redesign that cannot produce vanishing values

Status: paper derivation and exact rational arithmetic diagnostic. No Lean,
Lake, kernel, or CI execution. This concerns the family below at beta = 3/40;
it is not an impossibility statement about other parameters or constructions.

### 1. Family and growth assumptions

Let beta = 3/40 and lambda = 37/40. Let K tend to infinity through positive
integers, and choose a prime q = q(K) satisfying

    log K = o(q),        q log K = o(K).

These assumptions are stronger than needed but convenient. For example, choose the least prime q at least ceil(sqrt(K)); Bertrand's
postulate places it below twice that integer, which satisfies both conditions.
No prime number theorem in arithmetic progressions is needed below.

Set

    m = floor(beta K),
    A = {1,...,m},
    J = {j : beta K < j <= K and q divides j},
    h = |J|,       d = 6m,
    W(t) = product_(a=1)^m (t+a^2)^6,
    D(t) = product_(j in J) (t+j^2).

Then h ~ lambda K/q, h tends to infinity, h/K tends to zero,
h log K/K tends to zero, and d/K tends to 6 beta = 9/20.

Use the existing rational moment functional

    mu_X(t^e) = (-1)^e B_(2e+2) (2e+7)!/[720(2e+2)!],
    mu_X(1/(t+j^2)) = j^6(X-H_j^(7)) + 1/(2j) - 1/6.

Let G(X)_(i,l) = mu_X(W(t)t^(i+l)/D(t)) for 0 <= i,l < h and
Delta(X) = det G(X). Its leading coefficient has absolute value

    |lc Delta| = product_j j^6 product_(a,j)(j^2-a^2)^6.

Write Fmon = Delta/lc Delta and F = Delta/|lc Delta|. Let L be the least
positive integer clearing all coefficients of Fmon, equivalently of F,
and put Q = L F in Z[X]. At xi = zeta(7), the retained positive integral
realization gives F(xi) > 0 and therefore Q(xi) > 0.
Because F has leading coefficient +1 or -1 and L is the least clearing
integer, Q is primitive: a common coefficient divisor would divide L and
give a smaller clearing integer.

The conclusion proved below is

    liminf log Q(xi)/(K h) >= E + 448/185 > 79/185,

where E = -1.883245634347271... . In particular Q(xi) tends to infinity,
so this specific redesign does not produce integer-normalized values
tending to zero.

### 2. Exact real energy in the limit h/K -> 0

The positive density is

    w7(y) = y^7 g^(6)(y)/360,   g(y) = 1/(exp(2 pi y)-1).

Andreief's identity gives

    Delta(xi) = 1/h! integral_[0,infinity)^h
      product_(i<l)(y_i^2-y_l^2)^2
      product_i [ W(y_i^2) w7(y_i)/D(y_i^2) ] dy_1 ... dy_h.

Put x_i = y_i/K, u_a = a/K, and v_j = j/K. In this expression the total
power of K is K^(2dh+6h), exactly the power in |lc Delta|. Define

    rho_K(x) = K^(-7) w7(Kx),
    Wtilde_K(x^2) = product_a (x^2+u_a^2)^6,
    Dtilde_K(x^2) = product_j (x^2+v_j^2).

Thus F(xi) is exactly the scaled integral

    1/h! integral product_(i<l)(x_i^2-x_l^2)^2
      product_i [Wtilde_K(x_i^2) rho_K(x_i)/Dtilde_K(x_i^2)] dx

divided by

    product_j v_j^6 product_(a,j)(v_j^2-u_a^2)^6.

On each compact subinterval of (0,infinity),

    K^(-1) log rho_K(x) -> -2 pi x,
    K^(-1) log Wtilde_K(x^2) -> 6 integral_0^beta log(x^2+a^2) da.

The first follows directly from the positive series for g^(6). Globally,
rho_K(x) <= C(1+x^7) exp(-2 pi Kx); on a fixed positive compact interval
it is also bounded below by c x^7 exp(-2 pi Kx).

Let

    V(x) = 6 integral_0^beta log(x^2+a^2) da - 2 pi x.

The numerator Riemann estimate is uniform down to x=0. In fact,

    0 <= sum_(a=1)^m log(x^2+(a/K)^2)
           - K integral_0^(m/K) log(x^2+t^2) dt
      <= 2[log(m!) - m log m + m] = O(log K).

The upper bound is attained at x=0; differentiating the difference with
respect to x shows that it decreases. The endpoint change from m/K to
beta is harmless on compact intervals, and the negative linear tail
controls the remaining region.

The logarithm of the scaled integral, divided by Kh, tends to max V.
For the upper bound, use

    |x_i^2-x_l^2| <= (1+x_i^2)(1+x_l^2),
    Dtilde_K(x_i^2) >= beta^(2h).

The resulting product of one-dimensional integrals differs from ordinary
Laplace integrals by an O(h/K) logarithmic perturbation of V. The linear
negative tail of V controls these integrals uniformly. Also
log(h!)/(Kh) tends to zero.

For the lower bound, fix a small interval around the positive maximizer
of V. Place h disjoint boxes in this interval, of width comparable to
1/h, whose centers have spacing comparable to 1/h. On their product,
the Vandermonde square is at least exp(-O(h^2 log h)); the Dtilde factors
cost exp(-O(h^2)); the box volumes and h! cost exp(-O(h log h)). All these
logarithms are o(Kh), by h log K/K -> 0. First take K to infinity and then
shrink the fixed interval. This proves the matching lower bound.

Now

    V'(x) = 12 arctan(beta/x) - 2 pi,

so the unique maximizer is x_* = beta cot(pi/6) = sqrt(3) beta, and

    max V = 12 beta [log(beta/sin(pi/6)) - 1].

The product of v_j^6 has logarithm O(h). For the remaining product,
ordinary grid Riemann sums give

    6/(Kh) sum_(a,j) log(v_j^2-u_a^2)
      -> (6/lambda) integral_beta^1 integral_0^beta log(y^2-a^2) da dy.

The only singularity is the integrable logarithmic corner (a,y)=(beta,beta).
One may truncate this corner and then remove the truncation; the mesh
errors are controlled by q log K/K -> 0. The strict integer separation
j>a prevents an actual zero in the finite sum.

Consequently

    log F(xi)/(Kh) -> E,

    E = 12 beta [log(beta/sin(pi/6))-1] - C_beta/lambda,
    C_beta = 6 integral_beta^1 integral_0^beta log(y^2-a^2) da dy.

For H(x) = x^2 log(x)/2 - 3x^2/4, with H(0)=0,

    C_beta = 6[H(1+beta)-H(1-beta)-H(2beta)].

### 3. An actual denominator lower bound for p > K/5

Fix a prime K/5 < p <= K. All claims in this section hold for every such
prime once K is sufficiently large.

First, q>10, q<K/5, and q p>2K. Since every j in J is divisible by q,
p cannot divide j. For distinct j,l in J, p cannot divide j-l or j+l:
otherwise q p would divide a nonzero integer of absolute value at most
2K. Hence the nodes z_j=-j^2 are pairwise distinct modulo p, and their
Vandermonde matrix V_(i,j)=z_j^i and all D'(z_j) are p-adic units.

Second, 2m<p. The interval [j-m,j+m] contains at most one multiple of p.
Since p^2>2K and j is a p-unit, this proves

    v_p W(z_j) is either 0 or 6.

Third, polynomial division gives

    G(X) = P + V diag(b_j (X-H_j^(7)+e_j)) V^T,
    b_j = j^6 W(z_j)/D'(z_j),
    e_j = j^(-6)(1/(2j)-1/6).

Every entry of P is p-integral. Indeed its polynomial quotients have
degree at most d+h-2. For any moment index e in that range,
2e+2 < 6(p-1). By von Staudt--Clausen, the only possible p-denominator of
B_(2e+2) is a single p, and it occurs only when 2e+2=s(p-1) for an
integer 1<=s<=5. In that case the numerator product
(2e+3)...(2e+7) contains the factor (2e+2)+s = s p, which cancels it.
The denominator 720 is a p-unit.

Conjugating by V and dividing the leading diagonal matrix yields

    Fmon(X) = det(X I + T),
    T = diag(b_j^(-1)) V^(-1) P V^(-T)
          + diag(-H_j^(7)+e_j).

The first summand has all entries of valuation at least -6. The e_j are
p-integral. Meanwhile

    H_j^(7) = p^(-7) H_floor(j/p)^(7) + a p-integral rational.

Since floor(j/p) is in {0,1,2,3,4}, the nonzero H_floor(j/p)^(7) are
p-units for all sufficiently large p: only finitely many fixed numerator
primes are excluded. Therefore p^7 T is p-integral, and modulo p it is
diagonal, with a nonzero entry exactly when j>p.

Let t_p = #{j in J:j>p}. The coefficient of Y^(h-t_p) in
det(Y I+p^7 T) is a p-unit: modulo p it is the product of precisely the
t_p nonzero diagonal entries. The corresponding coefficient of Fmon
therefore has valuation exactly -7 t_p. In the notation

    c_K(p) = -min_coefficient v_p(Fmon),

this proves the actual lower bound

    c_K(p) >= 7 t_p.

This is not a bound inferred from the leading coefficient. It exhibits
a specific coefficient with an exact valuation.

### 4. Summing the forced denominator and comparing

Writing theta(x)=sum_(p<=x) log p, the lower bound gives

    log L >= 7 sum_(j in J) [theta(j)-theta(K/5)]_+.

The ordinary PNT is uniform at j in [K/5,K], in the form theta(j)=j+o(K).
Summing its error over the h nodes still gives o(Kh). The q-grid Riemann
sum then gives

    liminf log L/(Kh)
      >= (7/lambda) integral_(1/5)^1 (y-1/5) dy
       = 7(4/5)^2/(2lambda)
       = 448/185.

At beta=3/40, the exact energy simplifies to

    E = 9/20 - (108/37)log 2 + (36/37)log(3/2)
          + (111/40)log(37/32) - (5547/1480)log(43/32).

No numerical enclosure is needed for a positive gap. Since
log(y^2-a^2) <= 2 log y,

    C_beta <= 12 beta integral_beta^1 log y dy
            = 12 beta (-lambda-beta log beta).

Consequently

    E >= 12 beta log 2 + (12 beta/lambda) log beta
       = (9/10) log 2 - (36/37) log(40/3).

The positive atanh series gives log 2 > 2/3. Also

    exp(8/3) > sum_(n=0)^5 (8/3)^n/n!
             = 49621/3645
             = 40/3 + 1021/3645,

so log(40/3)<8/3. Therefore

    E > 3/5 - 96/37 = -369/185,
    E+448/185 > 79/185 > 0.

As a separate optional diagnostic, finite rational atanh sums with explicit
geometric tails give -1.883246 < E < -1.883245. This sharper numerical
enclosure is not used in the proof; the displayed elementary inequalities
are sufficient for the positive gap.

Combining the exact energy limit with the denominator lower bound proves

    liminf log Q(xi)/(Kh) > 79/185.

Since Kh tends to infinity, Q(xi) tends to infinity. The obstruction already
comes from primes greater than K/5; improvements at small primes cannot
repair this family at the stated parameters. The argument does not rule
out changing beta, the numerator multiplicities, or the construction.
