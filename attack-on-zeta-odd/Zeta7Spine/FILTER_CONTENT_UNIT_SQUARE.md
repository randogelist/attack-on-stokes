# Filter-prime content from a unit-square basis

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: symbolic paper derivation and read-only source inspection.

This note proves a new lower bound for the coefficient content of the
**actual retained rational-pole determinant**. It includes the harmonic
pole terms through the existing exact dense-pole lemma. The resulting
aggregate saving is positive and of order \(K^2\). It does not establish
the order \(K^2\log\log K\) recovery required for a bounded filter cost.

The final section proves a precise limitation of this pointwise
fixed-divisor method. That limitation concerns the method's certified
score; it is not an upper bound on the actual determinant content.

## 1. Objects and finite hypotheses

Let \(K\) be a positive integer and retain

\[
N=\lfloor3K/40\rfloor,\qquad \ell=K-N,\qquad
q=\prod_{11<p\le\lfloor\sqrt{\log K}\rfloor}p,\qquad r=6q,
\]

\[
A=\{q,2q,\ldots,q\lfloor N/q\rfloor\},\qquad
J=\{j:N<j\le K,\ \gcd(j,q)>1\},
\]

\[
d=r|A|,\qquad h=|J|,\qquad
g=\ell-h=\#\{j:N<j\le K,\ \gcd(j,q)=1\}.
\]

Put

\[
W(t)=\prod_{a\in A}(t+a^2)^r,\qquad
D_J(t)=\prod_{j\in J}(t+j^2).
\]

The actual rational moment functional and determinant are

\[
\mu_{\rm poly}(t^e)
=(-1)^eB_{2e+2}\frac{(2e+7)!}{720(2e+2)!},
\]

\[
\mu_X((t+j^2)^{-1})
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16,
\qquad
\Delta_K(X)=
\det_{0\le i,l<h}\mu_X\!\left(\frac{Wt^{i+l}}{D_J}\right).
\]

All statements below use this single-variable pencil. There is no
replacement by independently labelled pole parameters.

Fix a filter prime \(p\mid q\), so \(p\ge13\), and assume \(h>0\).
Define

\[
\tau=2^{\omega(q)},\qquad
a=\lfloor\log_p(2K)\rfloor,\qquad
D_*=2d+2K+2h+3,\qquad
\Lambda=\lfloor\log_p(D_*+1)\rfloor.
\]

For the finite content estimate we impose

\[
\boxed{2d\ge13K/36.}
\tag{F1}
\]

This holds eventually for the retained family: \(q=K^{o(1)}\) and
\(d=6q\lfloor N/q\rfloor=(9/20)K+o(K)\).
The weaker, exact condition used by the proof is displayed in Section 4.

Write \(\gamma_p(P)=\min_i v_p([X^i]P)\) for Gauss coefficient valuation,
with \(v_p(0)=+\infty\).

## 2. A monic basis with an exact unit-square fixed divisor

Let \(m=(p-1)/2\). For each \(j\ge0\), write uniquely

\[
j=mn_j+(s_j-1),\qquad
1\le s_j\le m,\qquad n_j=\lfloor j/m\rfloor.
\]

Define distinct integer nodes and monic polynomials by

\[
u_j=s_j+pn_j,\qquad
f_i(t)=\prod_{0\le j<i}(t+u_j^2),\qquad
\nu_i=\lfloor i/m\rfloor+
v_p\!\left(\lfloor i/m\rfloor!\right).
\tag{F2}
\]

The empty product \(f_0=1\) is included. Each \(f_i\) is a monic
integer polynomial of degree \(i\); the transition from
\(1,t,\ldots,t^{h-1}\) to \(f_0,\ldots,f_{h-1}\) has determinant one.

For every \(z\in\mathbb Z_p^\times\),

\[
\boxed{v_p(f_i(-z^2))\ge\nu_i.}
\tag{F3}
\]

To prove this, choose the sign of \(z\) so that
\(z=s+py\), with \(1\le s\le m\) and \(y\in\mathbb Z_p\).
The nodes in each branch \(s'\) occur consecutively as
\(s'+pk\). Distinct branches represent distinct pairs of nonzero
residues modulo \(p\), so factors from \(s'\ne s\) are units.
In branch \(s\),

\[
(s+pk)^2-(s+py)^2
=p(k-y)\bigl(2s+p(k+y)\bigr),
\]

and the second factor is a unit. If \(n_s(i)\) nodes of this branch
occur among the first \(i\) nodes, their contribution is

\[
n_s(i)+v_p\!\left(\prod_{k=0}^{n_s(i)-1}(y-k)\right)
\ge n_s(i)+v_p(n_s(i)!).
\]

The last inequality is the usual integer-valued binomial-polynomial
divisibility, equivalently obtained by counting every residue class
modulo \(p^e\). Since \(n_s(i)\ge\lfloor i/m\rfloor\), (F3) follows.
It is exact: choose a branch with the smaller count
\(n=\lfloor i/m\rfloor\) and evaluate at its next node \(s+pn\).

On the zero class \(z\in p\mathbb Z_p\), all the factors of \(f_i(-z^2)\)
are units. The useful large valuation on that class will come from \(W\).

## 3. Dense completion and explicit CRT errors

Introduce the exact missing-pole polynomial

\[
E(t)=\frac{\prod_{j=1}^K(t+j^2)}{D_J(t)}
=\prod_{j=1}^N(t+j^2)
 \prod_{\substack{N<j\le K\\(j,q)=1}}(t+j^2)
\in\mathbb Z[t].
\tag{F4}
\]

For \(z\in\mathbb Z_p^\times\), we claim

\[
v_p(E(-z^2))\ge U_p,
\tag{F5}
\]

where the nonnegative integer

\[
\boxed{
U_p=
\max\left(0,\,
2v_p(N!)+
2\left\lfloor\frac{gp}{(p-1)^2}\right\rfloor
-2\tau a-2\right).
}
\tag{F6}
\]

The first product in (F4) has valuation at least \(2v_p(N!)\):
each of the two consecutive products
\(\prod_{j=1}^N(j-z)\) and \(\prod_{j=1}^N(j+z)\)
is divisible by \(N!\) in \(\mathbb Z_p\).

Here are the errors for the second product. For a unit residue
\(v\bmod p^e\), let

\[
C_e(v)=\#\{j:N<j\le K,\ (j,q)=1,\ j\equiv v\pmod{p^e}\}.
\]

Since \(q\) is squarefree and \(p\mid q\), inclusion-exclusion over
divisors of \(q/p\), followed by CRT, gives

\[
\left|C_e(v)-
\frac{\ell}{p^e}\frac{\varphi(q/p)}{q/p}\right|
\le\tau/2.
\tag{F7}
\]

Indeed, for each divisor \(b\mid q/p\), the two congruences
\(j\equiv v\bmod p^e\) and \(b\mid j\) specify one residue class
modulo \(bp^e\); its count in an interval of \(\ell\) consecutive
integers differs from \(\ell/(bp^e)\) by at most one.

Ordinary inclusion-exclusion also gives

\[
|g-\ell\varphi(q)/q|\le\tau.
\]

Using
\(\varphi(q/p)/(q/p)=(\varphi(q)/q)p/(p-1)\), we obtain

\[
\left|C_e(v)-
\frac{g}{(p-1)p^{e-1}}\right|
\le\tau/2+\frac{\tau}{(p-1)p^{e-1}}
\le\tau.
\tag{F8}
\]

Apply (F8) to the residues \(z\) and \(-z\), and sum only
\(e=1,\ldots,a\). Higher valuations are nonnegative and may be
discarded. This gives

\[
\begin{aligned}
v_p\!\left(
\prod_{\substack{N<j\le K\\(j,q)=1}}(j^2-z^2)\right)
&\ge
\frac{2gp}{(p-1)^2}(1-p^{-a})-2\tau a\\
&\ge
\frac{2gp}{(p-1)^2}-2\tau a-2.
\end{aligned}
\tag{F9}
\]

For the last inequality, \(p^a>2K/p\), \(g\le K\), and \(p\ge13\)
give
\(2gp\,p^{-a}/(p-1)^2<p^2/(p-1)^2<2\).
Using an exact root only raises the valuation to \(+\infty\).
Taking floors and combining with the first product proves (F5).

The upper and lower bounds needed below are

\[
U_p\le\frac{2N}{p-1}+\frac{2gp}{(p-1)^2},
\tag{F10}
\]

\[
U_p\ge
\frac{2N}{p-1}+\frac{2gp}{(p-1)^2}
-(2\tau+2)a-6.
\tag{F11}
\]

For (F11), use Legendre's digit-sum bound
\(v_p(N!)\ge N/(p-1)-(a+1)\) and
\(\lfloor x\rfloor\ge x-1\).
The maximum with zero can only improve the lower bound.

## 4. The zero class does not limit these divisors

Every \(a\in A\) is divisible by \(p\). Hence for \(z\in p\mathbb Z_p\),

\[
v_p(W(-z^2))\ge2d.
\tag{F12}
\]

All other factors are integer-valued there. On units \(W(-z^2)\)
is itself a unit, and (F3), (F5) apply.
Thus, provided

\[
2d\ge U_p+2\nu_{h-1},
\tag{F13}
\]

the polynomial
\(W(-z^2)E(-z^2)f_i(-z^2)f_l(-z^2)\)
has valuation at least \(U_p+\nu_i+\nu_l\) for every \(z\in\mathbb Z_p\)
and every \(0\le i,l<h\).

Condition (F1) implies (F13) uniformly over all filter primes. Indeed,

\[
\nu_{h-1}
\le\frac{2ph}{(p-1)^2},
\]

and (F10), \(g+h=\ell\), and \(h\le\ell\) give

\[
\begin{aligned}
U_p+2\nu_{h-1}
&\le
\frac{2N}{p-1}+\frac{2p(g+2h)}{(p-1)^2}\\
&\le
\frac{2N}{p-1}+\frac{4p\ell}{(p-1)^2}\\
&\le
\frac N6+\frac{13\ell}{36}
=\frac{13K-7N}{36}
\le\frac{13K}{36}.
\end{aligned}
\tag{F14}
\]

Both functions of \(p\) were bounded at \(p=13\).
Multiplication by \(z^7\) preserves the established lower valuation.

## 5. Transfer through the actual rational poles

The exact dense-pole lemma in the pinned arithmetic note, Section I.6,
states the following. For \(A(z)\in\mathbb Q[z]\), \(\deg A\le D_*\),
\(D_*\ge2K\), and \(v_p(A(n))\ge0\) for every integer \(n\),

\[
\gamma_p\!\left[
\tau_{7,X}\!\left(
\frac{(K!)^2 A(z)}
{\prod_{0<|s|\le K}(z-s)}
\right)\right]
\ge-8\Lambda-v_p(720).
\tag{F15}
\]

Here \(\tau_{7,X}\) is the actual algebraic functional on polynomial
parts and simple integer poles. Its pole values contain the harmonic
sums and the common variable \(X\). The proof of (F15) bounds both
the polynomial quotient and all of those residue terms.
Since \(p\ge13\), \(v_p(720)=0\).

For each \(i,l<h\), set \(u_{i,l}=U_p+\nu_i+\nu_l\) and apply (F15) to

\[
A_{i,l}(z)=
p^{-u_{i,l}}z^7
W(-z^2)E(-z^2)f_i(-z^2)f_l(-z^2).
\]

Section 4 proves the required integer-valued condition.
The degree is at most

\[
7+2d+2(K-h)+2i+2l
\le2d+2K+2h+3=D_*.
\]

Moreover,

\[
\prod_{j=1}^K(j^2-z^2)
=(-1)^K\prod_{0<|s|\le K}(z-s).
\]

The factor \(E\) cancels precisely the artificially added poles.
Using the exact pullback
\(\mu_X(R)=\tau_{7,X}(z^7R(-z^2))\), (F15) therefore gives

\[
\boxed{
\gamma_p\!\left[
\mu_X\!\left(\frac{W f_i f_l}{D_J}\right)\right]
\ge
\nu_i+\nu_l+U_p-2v_p(K!)-8\Lambda.
}
\tag{F16}
\]

This is a bound for every coefficient of each actual affine matrix
entry. In particular it includes, without deletion, its diagonal
harmonic pole contribution.

The basis transition has determinant one. Expanding the determinant
and summing the row and column valuations proves the finite bound

\[
\boxed{
\gamma_p(\Delta_K)
\ge
2\sum_{i=0}^{h-1}\nu_i
+h\bigl(U_p-2v_p(K!)-8\Lambda\bigr).
}
\tag{F17}
\]

## 6. An explicit uniform lower bound

For \(i<h\), Legendre's formula and the definition of \(\nu_i\) imply

\[
\nu_i
\ge\frac{2pi}{(p-1)^2}-a-3.
\]

Indeed, with \(n=\lfloor i/m\rfloor\le K\),
\(v_p(n!)\ge n/(p-1)-(a+1)\) and
\(n\ge i/m-1\). Summing, and using
\(2p/(p-1)^2<1\), gives

\[
2\sum_{i<h}\nu_i
\ge\frac{2ph^2}{(p-1)^2}-h(2a+7).
\tag{F18}
\]

Insert (F11), (F18), and \(v_p(K!)\le K/(p-1)\) into (F17).
The quadratic main terms simplify exactly:

\[
\begin{aligned}
&\frac{2ph^2}{(p-1)^2}
+h\left(
\frac{2N}{p-1}+\frac{2gp}{(p-1)^2}-\frac{2K}{p-1}
\right)\\
&\qquad=
\frac{2ph(h+g)}{(p-1)^2}-\frac{2h(K-N)}{p-1}
=\frac{2h\ell}{(p-1)^2}.
\end{aligned}
\]

We have therefore proved the uniform actual-content estimate

\[
\boxed{
\gamma_p(\Delta_K)
\ge
\frac{2h\ell}{(p-1)^2}
-h\bigl[(2\tau+4)a+8\Lambda+13\bigr]
\qquad(p\mid q).
}
\tag{F19}
\]

Its finite hypotheses are those in Section 1. No content hypothesis,
prime-distribution hypothesis, AHVRPNT input, or irrationality
assumption is used.

## 7. Aggregate saving and its rate

Put \(T=\lfloor\sqrt{\log K}\rfloor\) and
\(\Gamma_K=\sum_{p\mid q}\gamma_p(\Delta_K)\log p\).
The elementary bounds

\[
a\log p\le\log(2K),\qquad
\Lambda\log p\le\log(D_*+1)
\]

give from (F19)

\[
\begin{aligned}
\Gamma_K
&\ge
2h\ell\sum_{11<p\le T}\frac{\log p}{(p-1)^2}\\
&\quad-
h\,\pi(T)\left[
(2\tau+4)\log(2K)+8\log(D_*+1)+13\log T
\right].
\end{aligned}
\tag{F20}
\]

For the retained family, \(d+h\le2K\) eventually, so
\(D_*+1\le6K+4\). Also
\(\tau\le q=K^{o(1)}\), \(\pi(T)\le T\), and \(h\le K\).
The error in (F20) is therefore

\[
O\!\left(K\tau\sqrt{\log K}\log K\right)=o(K^2).
\]

The retained selector has
\(h/K\to\lambda=37/40\) and \(\ell/K\to\lambda\).
The positive series
\(\sum_{p>11}\log p/(p-1)^2\) converges. Consequently

\[
\boxed{
\liminf_{K\to\infty}\frac{\Gamma_K}{K^2}
\ge
\frac{1369}{800}
\sum_{p>11}\frac{\log p}{(p-1)^2}
>0.
}
\tag{F21}
\]

For any fixed filter prime \(p>11\), the same proof gives

\[
\liminf_{K\to\infty}
\frac{\gamma_p(\Delta_K)}{K^2}
\ge\frac{1369}{800(p-1)^2}.
\tag{F22}
\]

For example, \(p=13\) and \(\log13>2\) imply

\[
\boxed{
\liminf_{K\to\infty}
\frac{\gamma_{13}(\Delta_K)\log13}{K^2}
>\frac{1369}{57600}.
}
\tag{F23}
\]

The rational bound in (F23) is larger than the earlier diagnostic
\(6169/648000\): their difference is \(36929/2592000>0\).
This establishes a genuine amount of positive quadratic content.
It does **not** show that the actual four-prime denominator cost
fits its allowance. That earlier diagnostic used only a loose lower
bound for the raw four-prime leading-coefficient cost; the actual
raw cost is larger.

The raw aggregate leading cost is
\(R_K=(333/800)K^2\log\log K+O(K^2)\).
Thus (F21) supplies a positive \(K^2\)-scale saving, while the
required bounded filter cost needs
\(\Gamma_K=R_K-O(K^2)\). The latter statement is not proved.
The finite external example with \(q=13,K=182\) is a different
selector; no asymptotic conclusion about the retained \(q_K\)
sequence is drawn from it.

## 8. A precise limitation of pointwise basis scaling

There is a matching scale limitation for the method just used.
The conclusion here bounds the score obtained from pointwise
divisibility, **not** \(\gamma_p(\Delta_K)\).

Let \(b_0,\ldots,b_{h-1}\in\mathbb Q_p[t]\) be any monic polynomials
with \(\deg b_i=i\). Suppose real row weights \(e_i\) are justified
by the pointwise inequalities

\[
v_p\!\left(
W(-z^2)E(-z^2)b_i(-z^2)b_l(-z^2)
\right)\ge e_i+e_l
\quad(z\in\mathbb Z_p^\times).
\tag{F24}
\]

In particular (F24) is necessary for any uniform pointwise extraction
on all of \(\mathbb Z_p\). Since \(p\mid q\), the factor \(W(-z^2)\)
is a unit on this set and makes no contribution to (F24).

Assume also \(p\le K/10\), which holds for all retained filter
primes eventually. Set \(t_0=\lfloor K/p\rfloor+1\).
Use \(h\) balanced nodes

\[
x_{s,k}=-(s+p(t_0+k))^2,\qquad 1\le s\le m,
\quad 0\le k<n_s,
\]

where \(n_s\in\{\lfloor h/m\rfloor,\lceil h/m\rceil\}\) and
\(\sum_s n_s=h\). All corresponding positive square roots exceed
\(K\), so \(E(x_{s,k})\ne0\).

Let \(V\) be the Vandermonde determinant on these nodes. The
evaluation determinant of the \(b_i\) is exactly \(V\).
The diagonal cases of (F24), followed by the ultrametric determinant
bound, give

\[
2\sum_i e_i
\le2v_p(V)+\sum_{s,k}v_p(E(x_{s,k})).
\tag{F25}
\]

Across distinct branches the squared differences are units.
Inside a branch their valuation is \(1+v_p(k-l)\). Consequently

\[
\begin{aligned}
v_p(V)
&=\sum_s\left[
\binom{n_s}{2}+\sum_{j=1}^{n_s-1}v_p(j!)
\right]\\
&\le\frac{p}{p-1}\sum_s\binom{n_s}{2}
\le\frac{ph^2}{(p-1)^2}.
\end{aligned}
\tag{F26}
\]

The last bound uses the balanced branch sizes and
\(\sum_s n_s(n_s-1)\le h^2/m\).

Only the \(p\)-unit roots of \(E\) contribute to the second term
of (F25). Their number is exactly

\[
M=N-\lfloor N/p\rfloor+g.
\]

For each such root index \(j\), exactly one branch satisfies
\(s\equiv\pm j\bmod p\). In that branch one of the two factors
\(s+p(t_0+k)\pm j\) is a unit; the other is \(p\) times a
consecutive integer sequence of length \(n_s\).
All these nonzero factors have absolute value below \(5K\):
the positive square roots are at most
\(K+(p-1)/2+p\lceil h/m\rceil<7K/2\).

Put \(H=\lfloor\log_p(5K)\rfloor\).
Counting multiples of each \(p^e\) in the consecutive sequence
therefore gives the safe upper bound

\[
\sum_{s,k}v_p(x_{s,k}+j^2)
\le\frac{2ph}{(p-1)^2}+H+3.
\]

Summing over the \(M\) unit roots yields

\[
\sum_{s,k}v_p(E(x_{s,k}))
\le
M\left[\frac{2ph}{(p-1)^2}+H+3\right].
\tag{F27}
\]

Combining (F25)--(F27), using
\(h+M=K-\lfloor N/p\rfloor\),
\(\lfloor N/p\rfloor\ge N/p-1\), and
\(v_p(K!)\ge K/(p-1)-(a+1)\), proves

\[
\boxed{
2\sum_i e_i-2h\,v_p(K!)
\le
\frac{2h\ell}{(p-1)^2}
+K(2a+H+6).
}
\tag{F28}
\]

The left side is the ideal dense-pole pointwise extraction score,
even before subtracting the functional loss \(8h\Lambda\).
Formula (F17) realizes the same leading term, with the explicit
CRT and degree errors. After multiplication by \(\log p\) and
summation over the filter primes, the upper bound (F28) is
\(O(K^2)\), with an \(o(K^2)\) error.

Therefore changing the monic basis or its pointwise row weights
within this strategy cannot provide the required
\(K^2\log\log K\) content recovery. Any improvement of that order
must use information not captured by these uniform pointwise
divisors, such as a stronger cancellation theorem for
the full functional or its actual mixed minors.

Actual determinant cancellation can exceed a lower bound obtained
from pointwise divisibility. Accordingly (F28) proves no upper
bound on the true \(\Gamma_K\), no divergence of the true filter
denominator cost, and no impossibility of a different proof.

## Sources and evidence boundary

The original selector, exact functional, raw filter estimate, and
the full dense-pole lemma are in
[ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md](https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md),
Sections I.1--I.7, especially I.6 for (F15).

The retained content normalization and necessary recovery rate are in
[CONTENT_RECOVERY_RATE.md](https://github.com/randogelist/attack-on-stokes/blob/e7f610589afbd54d95cec3effcee811809cf298d/attack-on-zeta-odd/Zeta7Spine/CONTENT_RECOVERY_RATE.md).

The earlier polynomial-only estimates, harmonic-pole limitation, and
four-prime diagnostic are in
[ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt)
and
[ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt).

The unit-square basis, explicit CRT completion bound, full-functional
content bound (F17)--(F23), and method limitation (F28) are the new
paper derivations in this note. Independent mathematical review checked
the dense-pole scaling, zero-disc condition, degree bound, CRT errors,
and the Vandermonde proof of the method limitation, with no concrete
defect found. This is paper evidence, not native verification.

No local Lean, Lake, kernel, numerical script, hashing, runtime query,
or cofinal witness supply is involved.
