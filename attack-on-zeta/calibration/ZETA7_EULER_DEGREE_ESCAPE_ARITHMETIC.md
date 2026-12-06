# Euler--Hankel degree escape: arithmetic obstruction and exact minor identities

Date: 6 December 2026  
Stage: complete on-paper derivation; no Lean implementation or native acceptance is claimed for this extension  
Scope: the actual Euler zeta(7) roots, their reduced denominators, and both existing arithmetic tests

## 1. Statement and fixed objects

Retain the actual rational Euler sequence

$$
L_J=\frac{64}{63}\sum_{n=0}^{J-1}2^{-n-1}
  \sum_{r=0}^{n}(-1)^r\binom nr\frac1{(r+1)^7},
\qquad d_J=L_{J+1}-L_J.
$$

Let alpha=zeta(7), and let rho_(J,m) be the root of the actual rational
pencil det[X-L_(J+i+j)] with indices 0 through m. Put

$$
q_{J,m}=\operatorname{den}(\rho_{J,m}),\qquad
\delta_{J,m}=\rho_{J+1,m}-\rho_{J,m}>0.
$$

The previously constructed moment and variational theorems identify these
same roots and prove

$$
0<\alpha-\rho_{J+1,m}\le\delta_{J,m}.
$$

Those prerequisites passed the native work check at exact source
e69c4083e092def1318ac7479bf0061af504f8cb. The new conclusions below are paper
results, with a separate status from that earlier native evidence.

**Degree escape theorem.** For every sequence of integer pairs with
J tending to infinity and m/J tending to zero,

$$
\boxed{
\liminf\frac{\log q_{J,m}}{J}\ge\frac73\log2.
}
$$

Combining this arithmetic estimate with the uniform analytic result in
[the companion analysis](ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md) gives

$$
\boxed{
\liminf\frac1J\log\bigl(q_{J+1,m}\delta_{J,m}\bigr)
\ge\frac43\log2>0.
}
$$

Consequently, no sublinear-degree path can supply the adjacent arithmetic
admission. The original Chebyshev integer test also eventually fails on
every such path. The proof uses elementary binomial estimates for primes;
it uses neither the prime number theorem nor AHVRPNT.

## 2. A rational Schur-complement representation

For m>=1 define the rational vector and matrix

$$
b_{J,m}=(d_{J+i})_{0\le i<m},\qquad
A_{J,m}=[d_{J+i+j}-d_{J+i+j+1}]_{0\le i,j<m}.
$$

The exact moment representation gives

$$
d_n=\int y^n(1-y)\,d\nu(y),\qquad
A_{J,m}(i,j)=\int y^{J+i+j}(1-y)^2\,d\nu(y),
$$

where nu is the positive Euler measure with support throughout (0,1/2).
Thus A is positive definite. Change the coefficient basis from the
standard basis to e_0,e_1-e_0,...,e_m-e_(m-1). This transformation has
determinant one and transforms the pencil matrix into

$$
\begin{pmatrix}
X-L_J&-b_{J,m}^{T}\\
-b_{J,m}&A_{J,m}
\end{pmatrix}.
$$

Taking its Schur complement proves the exact rational formulas

$$
\boxed{
\rho_{J,m}=L_J+b_{J,m}^{T}A_{J,m}^{-1}b_{J,m},
\qquad s_{J,m}=\det A_{J,m}>0.
}
$$

For m=0 use rho_(J,0)=L_J and the empty determinant equal to one. This
representation is useful for valuations: the pole of L_J can be compared
directly with the pole of its correction term.

## 3. The common seventh-order prime pole

Fix a prime p>7 and integers J,m satisfying

$$
\frac{J+2m}{2}<p\le J.
$$

These inequalities imply p>2m. Write t=J-p>=0. Every integer t+r with
1<=r<=2m is strictly between zero and p. All rational congruences in this
section are in the localization of the rationals at p: their displayed
denominators are prime to p.

For p<=N<2p, only the reciprocal term with r+1=p can contribute to p^7 L_N
modulo p. In the outer Euler sum, Lucas' elementary binomial congruence
gives

$$
\binom n{p-1}\equiv0\pmod p
\quad(p\le n<2p-1),
\qquad \binom{p-1}{p-1}=1.
$$

One can obtain this congruence directly by comparing coefficients in
(1+x)^(p+a)=(1+x^p)(1+x)^a modulo p. It follows that

$$
\boxed{p^7L_N\equiv\frac{64}{63\,2^p}
\equiv\frac{32}{63}\pmod p.}
$$

For N=p+a with 0<=a<=p-2, the exact identity

$$
\binom{p+a}{p-1}=\frac p{a+1}\binom{p+a}{a}
$$

and the congruence binom(p+a,a)=1 modulo p give

$$
\boxed{
p^6d_{p+a}\equiv
\frac{16}{63}\frac{2^{-a}}{a+1}\pmod p.
}
$$

Here v_p(d_(p+a))>=-6. All other reciprocal terms are p-integral, and
the possible p-term has lost one pole order through the binomial factor.
For the Schur matrix and vector, every required increment lies in this
range because their largest index is J+2m-1<2p-1.

Define the rational m by m matrix

$$
B_m(T)_{ij}=\frac1{T+i+j+1}-\frac1{2(T+i+j+2)}.
$$

The preceding congruences give

$$
p^6A_{J,m}(i,j)\equiv
\frac{16}{63}2^{-t}\,2^{-i-j}B_m(t)_{ij}\pmod p.
$$

Thus p^6 A is invertible over the p-local integers whenever det B_m(t)
is a p-unit. In that case the Schur correction has valuation at least -6:
write A=p^(-6) Abar and b=p^(-6) bbar, obtaining
b^T A^(-1)b=p^(-6)bbar^T Abar^(-1)bbar. Consequently

$$
p^7\rho_{J,m}\equiv\frac{32}{63}\ne0\pmod p,
\qquad \boxed{v_p(q_{J,m})=7.}
$$

The remaining task is to bound the primes for which det B_m(t) vanishes
modulo p. The exact determinant below is what makes that bound uniform
for growing m.

## 4. Exact exceptional factor: a Jacobi numerator

For a nonnegative integer T put

$$
S_m(T)=\sum_{k=0}^{m}2^k\binom mk\binom{T+m}{m-k},
\qquad R_m(T)=m!\,S_m(T).
$$

S_m(T) is a positive integer. R_m is a monic integer polynomial of degree
m: in its kth term, multiplication by m! clears the denominator (m-k)!,
and the k=0 term is (T+1)...(T+m). With empty products equal to one,

$$
\boxed{
\det B_m(T)=
\frac{\prod_{i=0}^{m-1}(i!)^2}{2^m}
\frac{R_m(T)}{
\prod_{i=0}^{m-1}\prod_{j=0}^{m}(T+i+j+1)}.
}
$$

Here is a derivation, including the normalization. Let H_m(T) have entries
1/(T+i+j+1), the moment matrix for x^T dx on [0,1]. Its monic orthogonal
polynomial of degree m is

$$
\pi_m(x)=\frac{x^{-T}}{(T+m+1)_m}
\frac{d^m}{dx^m}\left[x^{T+m}(x-1)^m\right].
$$

The leading coefficient is one. Integration by parts m times proves
orthogonality to every polynomial of degree less than m. Boundary terms
vanish because of the order-m factor at 1 and the order-(T+m) factor at 0.
Leibniz' rule at x=2 gives

$$
\pi_m(2)=\frac{m!}{(T+m+1)_m}
\sum_{k=0}^{m}2^k\binom mk\binom{T+m}{m-k}
=\frac{R_m(T)}{(T+m+1)_m}.
$$

The bordered moment determinant for pi_m, followed by column operations
C_j <- C_j-2C_(j-1), from the rightmost column to the left, proves

$$
\det(2H_m(T)-H_m(T+1))=\det H_m(T)\,\pi_m(2).
$$

Finally, the Cauchy determinant gives

$$
\det H_m(T)=
\frac{\prod_{i=0}^{m-1}(i!)^2}
{\prod_{i,j=0}^{m-1}(T+i+j+1)}.
$$

Combining these identities yields the boxed formula. Equivalently,
S_m(T)=P_m^(0,T)(3) in the usual Jacobi normalization, but the explicit
finite sum above fixes the meaning without relying on that notation.

Apply the formula at t=J-p. Each denominator factor lies in {1,...,p-1},
and p>2m makes the factorial prefactor a unit. Therefore det B_m(t) is a
p-unit precisely when p does not divide R_m(t). Since R_m has integer
coefficients,

$$
R_m(t)\equiv R_m(J)\pmod p.
$$

Also p does not divide m!, so p divides R_m(J) exactly when p divides the
integer S_m(J). Thus every relevant prime outside the divisors of S_m(J)
survives to exact exponent seven in the reduced denominator of the root.
Removing the factorial is essential: it gives a small exceptional factor
for every sublinear m, rather than only for much smaller degree ranges.

## 5. Uniform denominator bound from elementary prime estimates

Write theta(x)=sum_(p<=x) log p. For sufficiently large J in the range
m<J/2, the preceding valuation result implies

$$
\log q_{J,m}\ge
7\left[
\theta(J)-\theta\!\left(\frac J2+m\right)-\log S_m(J)
\right].
$$

Indeed the product of exceptional primes is at most S_m(J). For m=0
take S_0=1. For 1<=m<=J, binomial coefficients increase up to their middle,
so

$$
S_m(J)\le3^m\binom{J+m}{m}
\le\left(\frac{3e(J+m)}m\right)^m.
$$

Hence log S_m(J)=o(J) whenever m=o(J), by x log(1/x)->0 as x->0.

The loss from shortening the dyadic prime interval is also o(J). Put
N=floor(J/2). If m<=N, every prime in (J/2,J/2+m] is greater than m and
divides binom(N+m,m). Therefore

$$
0\le\theta(J/2+m)-\theta(J/2)
\le\log\binom{N+m}{m}
\le m\log\!\left(\frac{e(N+m)}m\right)=o(J)
$$

along every sublinear-degree sequence. The m=0 loss is zero.

For completeness, the needed dyadic lower bound is elementary:

$$
\boxed{
\theta(J)-\theta(J/2)
\ge\frac{\log2}{3}J-O(\sqrt J\log J).
}
$$

First, primes in (n,2n] divide binom(2n,n), so summing the resulting upper
bounds over dyadic intervals gives theta(x)<=2(log2)x+O((log x)^2).
Second,

$$
\log\binom{2n}{n}\ge2n\log2-\log(2n+1).
$$

Primes p in (2n/3,n] contribute zero to this binomial coefficient, once
n is sufficiently large: the first valuation term is 2-2=0 and p^2>2n.
Primes in (n,2n] contribute exactly once. Primes at most 2n/3 contribute
at most theta(2n/3), apart from higher-power contributions bounded by
O(sqrt(n) log n): there are at most sqrt(2n) possible small prime bases,
and each contributes at most log(2n) in total. Thus

$$
\log\binom{2n}{n}
\le\theta(2n)-\theta(n)+\theta(2n/3)
+O(\sqrt n\log n).
$$

Insert theta(2n/3)<=4n(log2)/3+O((log n)^2) to obtain the boxed lower
bound for J=2n. Taking n=floor(J/2) gives the same estimate for all
integer J, with harmless lower-order changes.

Combining the dyadic lower bound and both entropy losses proves, uniformly
along J->infinity and m=o(J),

$$
\boxed{
\log q_{J,m}\ge\frac73(\log2)J-o(J).
}
$$

All terms in this argument concern the reduced denominator of the actual
root. No universal unreduced clearing estimate has been substituted for it.

## 6. Consequences for both admission routes

The companion analysis proves, for J->infinity and m=o(J),

$$
\frac1J\log\delta_{J,m}\longrightarrow-\log2.
$$

Its lower bound comes from restricting the positive moment measure to
any fixed interval [a,b] inside (0,1/2), together with a normalized
polynomial L2 lower bound whose logarithmic cost is O(m+log(m+1)). The
upper bound is the existing Euler envelope. This uniform dependence on
m is needed here; a fixed-degree asymptotic alone would not suffice.

Apply the denominator estimate at J+1. Since m/(J+1)->0 and (J+1)/J->1,

$$
\liminf\frac1J\log(q_{J+1,m}\delta_{J,m})
\ge\frac73\log2-\log2=\frac43\log2.
$$

The adjacent test B*q_(J+1,m)*delta_(J,m)<1 therefore eventually fails
for every B>=1, including B allowed to vary along the path.

For the original arithmetic test, let C_m=T_m(3) be the existing positive
integer normalization. Its Pell recurrence gives

$$
C_m=\frac{(3+2\sqrt2)^m+(3-2\sqrt2)^m}{2}
\le(3+2\sqrt2)^m.
$$

Consequently log(C_m^2)=o(J) for m=o(J), and

$$
\boxed{
\liminf\frac1J\log\frac{q_{J,m}}{2^J C_m^2}
\ge\frac43\log2.
}
$$

Thus 64*B*q_(J,m)<63*2^J*C_m^2 also eventually fails for every B>=1.
This is a conclusion about that explicit integer test and does not assume
that the separate Chebyshev trial bridge has already been formalized.

There are two precise cofinality consequences. First, any sequence of
adjacent witnesses with B tending to infinity must have m tending to
infinity. For each fixed upper bound M on m, the budget tends to infinity
as J tends to infinity; the remaining finite set of pairs has a positive
minimum budget. Second, there exist constants c>0 and J_0 such that any
successful adjacent test with J>=J_0 has m>=cJ. Otherwise choose successful
tests with J_n>=n and m_n/J_n<1/n, contradicting the theorem. The same
second conclusion holds for the original Chebyshev test.

These are necessary conditions. They do not prove that degree comparable
to J is sufficient. Paths with bounded J and growing m are also outside
the sublinear-degree obstruction.

## 7. Exact positive minor factorization of the adjacent gap

The denominator obstruction can be paired with an exact arithmetic target.
Define positive rational determinants, with empty determinant one,

$$
D_{J,r}=\det[d_{J+i+j}]_{0\le i,j<r},\qquad
K_{J,r}=\det[d_{J+i+j}-d_{J+i+j+1}]_{0\le i,j<r}.
$$

Their positivity follows from the moment weights (1-y)y^J and
(1-y)^2y^J. The exact identity is

$$
\boxed{
\delta_{J,m}=
\frac{D_{J,m+1}D_{J+1,m}}{K_{J,m}K_{J+1,m}}.
}
$$

A short proof uses Desnanot--Jacobi on the (m+2) by (m+2) matrix whose
first two rows are (1,...,1) and (L_J,...,L_(J+m+1)), and whose subsequent
rows are shifts (d_(J+i),...,d_(J+i+m+1)) for 0<=i<m. Its full determinant
is D_(J,m+1): first difference adjacent columns, then undo successive
row differences. Deleting its first two rows and its first and last
columns leaves D_(J+1,m). Its four single-deletion minors are the adjacent
Shanks numerators and denominators. Their denominators are (-1)^m K, and
their numerators are (-1)^m K*rho, by the same column operations and Schur
complement as in Section 2. Desnanot--Jacobi gives the boxed formula with
positive sign. The conventions include m=0, where it reads delta_(J,0)=d_J.

## 8. Primitive determinants and the remaining arithmetic target

Choose any positive integer M clearing all L_n needed for J through
J+2m+1. Put ell_n=M L_n and t_n=M d_n. Define integer determinants

$$
U_{J,r}=\det[t_{J+i+j}]_{i,j<r},\qquad
V_{J,m}=\det[t_{J+i+j}-t_{J+i+j+1}]_{i,j<m}.
$$

Let Atilde be the integer matrix in V and c=(t_J,...,t_(J+m-1))^T. Set

$$
P_{J,m}=\ell_J V_{J,m}+c^T\operatorname{adj}(\widetilde A)c,
\qquad g_{J,m}=\gcd(P_{J,m},M V_{J,m}).
$$

All U and V are positive integers. The root and its reduced denominator are

$$
\rho_{J,m}=\frac{P_{J,m}}{M V_{J,m}},\qquad
q_{J,m}=\frac{M V_{J,m}}{g_{J,m}}.
$$

For m=0 use V=1 and P=ell_J. The minor factorization cancels the entire
advanced determinant from the adjacent budget:

$$
\boxed{
q_{J+1,m}\delta_{J,m}
=\frac{U_{J,m+1}U_{J+1,m}}{g_{J+1,m}V_{J,m}}.
}
$$

Hence the finite test is exactly the integer inequality

$$
\boxed{
B\,U_{J,m+1}U_{J+1,m}<g_{J+1,m}V_{J,m}.
}
$$

This reformulation is independent of the chosen clearing multiple M:
both sides scale by the same factor if M is multiplied by an integer.
It identifies the precise cancellation that a successful arithmetic proof
must supply, through the actual primitive gcd and positive Hankel minors.

There is also a reduced-coordinate version. If successive roots are
p_0/q_0<p_1/q_1 in lowest terms, put

$$
c=p_1q_0-p_0q_1\in\mathbb Z_{>0}.
$$

Then q_1*delta=c/q_0, so the adjacent test is exactly B*c<q_0. Cofinal
admission asks for q_0/c to be unbounded over the actual root pairs.
Neither positivity of the minors nor their exact factorization supplies
that unboundedness. The degree escape theorem instead shows that a proof
must exploit growing degree, with a positive degree/cutoff ratio whenever
the cutoff J itself grows without bound.

## 9. Evidence scope and references

- [Previously checked variational construction](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean).
- [Previously checked adjacent structural closure](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerStructuralClosure.lean).
- [Matching prior native evidence](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json).
- [Companion uniform analytic proof](ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md).

The prime congruences, determinant numerator evaluation, entropy estimates,
degree escape theorem and primitive-minor reformulation in this document
are new paper derivations. No Lean execution, native acceptance, final
certification, cofinal arithmetic admission or unconditional irrationality
claim is attached to them.
