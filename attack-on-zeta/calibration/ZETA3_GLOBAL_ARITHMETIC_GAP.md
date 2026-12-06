# Zeta(3): the global arithmetic gap

Status: B-Tier paper assessment. This note introduces no Lean declaration,
native admission, irrationality assumption, or numerical experiment.
It uses the exact finite identities and real asymptotic results in the
[global orthogonal-polynomial spine](ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md)
and the [finite determinant increment companion](ZETA3_DETERMINANT_INCREMENT_EDGE_SEAM.md).
Their arithmetic scope is kept explicit.

**Conclusion.** The current global structure determines the approximation
error and important unreduced heights. It does not currently prove either
small reduced integer forms or cofinal success of the selected factorial
residues. A new arithmetic theorem specific to the reciprocal-cube moments
is still required.

## 1. Exact reduction and the missing gcd theorem

Let pi_n be the monic orthogonal polynomial for

\[
d\nu(t)=\tfrac12\log^2(t)\,dt,\qquad 0<t<1.
\]

Choose the primitive integer polynomial A_n=kappa_n*pi_n with positive
leading coefficient kappa_n. All its roots lie in (0,1), so A_n(1)>0.
For n>=1 set

\[
\ell_n=\operatorname{lcm}(1,\ldots,n),\qquad
H_i^{(3)}=\sum_{j=1}^i j^{-3},
\]
\[
Q_n=\ell_n^3A_n(1),\qquad
B_n=\ell_n^3\sum_{i=0}^n A_{n,i}H_i^{(3)}.
\]

Both B_n and Q_n are integers, Q_n>0, and the actual determinant root is

\[
r_n=\frac{B_n}{Q_n}.
\]

Writing r_n=a_n/q_n in lowest terms with q_n>0 gives exactly

\[
g_n=\gcd(|B_n|,Q_n),\qquad q_n=\frac{Q_n}{g_n}.
\tag{1.1}
\]

The established error asymptotic is

\[
E_n=\zeta(3)-r_n>0,\qquad n^4E_n\longrightarrow1.
\]

Consequently, along every sequence n_j tending to infinity,

\[
\boxed{
q_{n_j}E_{n_j}\longrightarrow0
\ \Longleftrightarrow\
q_{n_j}=o(n_j^4)
\ \Longleftrightarrow\
\frac{g_{n_j}n_j^4}{Q_{n_j}}\longrightarrow\infty.
}
\tag{1.2}
\]

This is an exact characterization of the missing cancellation for the
original reduced-form route. If it held, then for a hypothetical
zeta(3)=a/b with b>0, the positive integer a*q_n-b*a_n would be
at least 1, whereas b*q_n*E_n would tend to zero. Thus (1.2) is a
sufficient irrationality criterion.

It is not asserted to be necessary for irrationality, or for the
more general shifted-residue route.

The separate primitive-leading-coefficient divisibility theorem gives

\[
\ell_n^3\kappa_n\ge\ell_{2n}^3.
\]

Together with pi_n(1)^(1/n) -> 1/4 and the elementary bound
ell_(2n)>=2^(2n-1), this yields

\[
\liminf Q_n^{1/n}\ge16,\qquad
\liminf(Q_nE_n)^{1/n}\ge16.
\tag{1.3}
\]

These are lower bounds on the unreduced representation. They supply no
lower bound on g_n of the strength required in (1.2).

## 2. Positive Wronskians give lower denominator bounds

The exact finite identity is

\[
r_{n+1}-r_n
=\frac{\Delta_{n+1}^2}{S_nS_{n+1}}>0.
\tag{2.1}
\]

In reduced form, the integer

\[
a_{n+1}q_n-a_nq_{n+1}
=q_nq_{n+1}(r_{n+1}-r_n)
\]

is positive. Therefore

\[
q_nq_{n+1}\ge\frac1{r_{n+1}-r_n}.
\tag{2.2}
\]

For clarity, define the two error endpoints

\[
L_n=\frac1{(n+1)^2(n+2)^2},\qquad
U_n=\frac1{n^2(n+1)^2}.
\]

The strict enclosure L_n<E_n<U_n implies

\[
0<r_{n+1}-r_n<U_n-L_{n+1}<\frac8{n^5}.
\]

For the last inequality, put f(x)=1/[x^2(x+1)^2]. Then
U_n-L_(n+1)=f(n)-f(n+2), and
0<-f'(x)=2(2x+1)/[x^3(x+1)^3]<4/x^5 for x>0.
Thus

\[
\boxed{q_nq_{n+1}>\frac{n^5}{8}\qquad(n\ge1).}
\tag{2.3}
\]

The corresponding unreduced cross-difference is an integer and satisfies

\[
g_ng_{n+1}\mid
\bigl(B_{n+1}Q_n-B_nQ_{n+1}\bigr).
\tag{2.4}
\]

This gives an upper divisibility constraint on the gcd product, not the
large-gcd conclusion needed in (1.2). Neither positivity nor the exact
square determinant in (2.1) reverses this direction.

The normalized coefficient growth also has a different scope:

\[
\|\operatorname{coeff}(p_n)\|_1^{1/n}\longrightarrow3+2\sqrt2,
\qquad p_n=A_n/A_n(1).
\]

It describes relative coefficient sizes. Primitivity of A_n does not
control the gcd of its single harmonic readout B_n with Q_n.

## 3. Correct interval width and the remaining phase condition

The width of one strict enclosure is

\[
\boxed{
W_n=U_n-L_n
=\frac4{n^2(n+1)(n+2)^2}
\sim4n^{-5}.
}
\tag{3.1}
\]

The constant 8 in Section 2 concerns U_n-L_(n+1), not this width.

Put c_n=r_n+L_n. The strict interval is

\[
c_n<\zeta(3)<c_n+W_n.
\]

For F=k!, the shifted certificate is precisely the finite condition

\[
\boxed{\{Fc_n\}+FW_n\le1.}
\tag{3.2}
\]

The width estimates allow FW_n to be made small by choosing n large.
They do not determine the fractional part of Fc_n.

Indeed, suppose provisionally that the target x were rational and that
Fx were an integer. When 0<F(x-c_n)<1,

\[
\{Fc_n\}=1-F(x-c_n),
\]

and therefore

\[
\{Fc_n\}+FW_n
=1+F(c_n+W_n-x)>1.
\tag{3.3}
\]

Every sufficiently narrow strict enclosure then fails the certificate.
Thus shrinking widths alone cannot force escape from the forbidden
residue interval.

An independent arithmetic route would have to prove actual occurrences
of (3.2), or another sufficient separation statement, using more than
the real widths. Rewriting cofinal occurrence as a new hypothesis does
not supply that theorem.

## 4. A rational orthogonal-polynomial countermodel

The following construction shows that even the generic finite
orthogonal-polynomial identities, both endpoint readouts, the mass
normalization, and the eta-to-zeta ratio do not alone force irrationality.

It is a countermodel to that collection of general properties, not to
the full reciprocal-cube moment sequence.

### 4.1 Positive polynomial measures and exact masses

On (0,1), define

\[
g_6(t)=\frac{2-t}{4}+\frac{33}{4}(1-t)^6,
\qquad
g_7(t)=\frac{2-t}{4}+\frac{55}{8}(1-t)^7,
\]
\[
g(t)=\frac{17}{62}g_6(t)+\frac{45}{62}g_7(t).
\]

Set

\[
d\widetilde\nu=(1-t)^2(1+t)g(t)\,dt,\qquad
d\widetilde\mu=\frac{d\widetilde\nu}{1-t},\qquad
d\widetilde\sigma=\frac{d\widetilde\nu}{1+t}.
\tag{4.1}
\]

All three densities are positive on (0,1) and are polynomials with
rational coefficients. Hence all their moments are rational.

Here are complete finite mass calculations. The base term
g_0=(2-t)/4 contributes, in the order (nu,mu,sigma),

\[
\left(\frac{43}{240},\frac{13}{48},\frac7{48}\right).
\]

An additional term A*(1-t)^m in g contributes

\[
A\left(
\frac{m+5}{(m+3)(m+4)},
\frac{m+4}{(m+2)(m+3)},
\frac1{m+3}
\right),
\tag{4.2}
\]

by integrating powers of 1-t and writing t=1-(1-t).
For g_6 and g_7 this gives respectively

\[
\left(\frac{19}{16},\frac{17}{12},\frac{17}{16}\right),
\qquad
\left(\frac{223}{240},\frac{10}{9},\frac56\right).
\]

Taking the stated convex combination yields

\[
\boxed{
\widetilde\nu([0,1])=1,\quad
\widetilde\mu([0,1])=\frac{889}{744},\quad
\widetilde\sigma([0,1])=\frac{889}{992}
=\frac34\,\widetilde\mu([0,1]).
}
\tag{4.3}
\]

In particular, the common target
x_tilde=mu_tilde([0,1]) is rational even though the same 3/4 relation holds.

### 4.2 The same strict beta enclosure

Let d beta=(1-t)dt/2 and put

\[
h(t)=\frac{d\widetilde\mu}{d\beta}=2(1+t)g(t).
\]

For the base term,

\[
2(1+t)g_0(t)=1+\frac{t(1-t)}2.
\]

Consequently h(t)>1 for 0<t<1.

Also g_7<=g_6 on [0,1], so h<=h_6:=2(1+t)g_6. Direct factorization gives

\[
1-t^2h_6(t)
=(1-t)(1+t)
\left[
1-\frac{t^3}{2(1+t)}
-\frac{33}{2}t^2(1-t)^5
\right].
\]

For 0<=t<=1,

\[
\frac{t^3}{2(1+t)}\le\frac14,\qquad
t^2(1-t)^5\le\bigl(t(1-t)^2\bigr)^2\le\frac{16}{729}.
\]

The last bound follows from the explicit nonnegative identity

\[
\frac4{27}-t(1-t)^2
=\left(t-\frac13\right)^2\left(\frac43-t\right).
\]

Thus the bracket is at least

\[
\frac34-\frac{33}{2}\frac{16}{729}
=\frac{377}{972}>0.
\]

We have proved the pointwise strict inequalities

\[
\boxed{d\beta<d\widetilde\mu,\qquad
t^2\,d\widetilde\mu<d\beta\quad(0<t<1).}
\tag{4.4}
\]

Use the already established finite beta minimum

\[
\Lambda_j(\beta,1)
=\min_{\deg q\le j,\ q(1)=1}\int q^2\,d\beta
=\frac1{(j+1)^2(j+2)^2}.
\tag{4.5}
\]

The first inequality in (4.4) gives
Lambda_n(mu_tilde,1)>Lambda_n(beta,1): apply it to the actual mu_tilde
minimizer, which is a nonzero polynomial. For the upper bound, let d be
the degree-at-most-(n-1) beta minimizer. Then t*d is admissible at degree
n and (4.4) gives

\[
\Lambda_n(\widetilde\mu,1)
\le\int t^2d(t)^2\,d\widetilde\mu
<\int d(t)^2\,d\beta
=\Lambda_{n-1}(\beta,1).
\]

Hence for every n>=1,

\[
\boxed{
L_n<\Lambda_n(\widetilde\mu,1)<U_n.
}
\tag{4.6}
\]

This is exactly the same strict enclosure and therefore gives the same
leading constant n^4*Lambda_n(mu_tilde,1)->1.

### 4.3 Rational readouts and the exact finite identities

Let pi_tilde_n be the monic orthogonal polynomial for nu_tilde.
Its coefficients are rational by finite rational linear algebra.
Its roots are simple and lie in (0,1).

Normalize p_tilde_n=pi_tilde_n/pi_tilde_n(1), and write its coefficients
as c_tilde_(n,i). Put

\[
m_j=\int t^j\,d\widetilde\nu\in\mathbb Q,\qquad
H_i=\sum_{j=0}^{i-1}m_j,
\]
\[
\widetilde r_n^+=\sum_i\widetilde c_{n,i}H_i\in\mathbb Q.
\]

Since

\[
\int t^i\,d\widetilde\mu=x_{\rm tilde}-H_i,
\]

we have x_tilde-r_tilde_n^+=int p_tilde_n dmu_tilde.
Orthogonality of p_tilde_n against
(p_tilde_n-1)/(1-t), a polynomial of degree below n, gives

\[
\boxed{
x_{\rm tilde}-\widetilde r_n^+
=\int\widetilde p_n^2\,d\widetilde\mu
=\Lambda_n(\widetilde\mu,1)>0.
}
\tag{4.7}
\]

The final equality follows by completion of the square: if q(1)=1
and deg q<=n, then q-p_tilde_n=(1-t)v with deg v<n, so the cross
term is the nu_tilde orthogonality equation.

The reflected rational readout is

\[
\widetilde r_n^-=
\frac4{3\,\widetilde\pi_n(-1)}
\int
\frac{\widetilde\pi_n(-1)-\widetilde\pi_n(t)}{1+t}
\,d\widetilde\nu(t)\in\mathbb Q.
\tag{4.8}
\]

The integrand is a polynomial with rational coefficients. Using the
mass identity (4.3) and orthogonality against
(pi_tilde_n(t)-pi_tilde_n(-1))/(1+t) gives

\[
\boxed{
x_{\rm tilde}-\widetilde r_n^-
=\frac4{3\,\widetilde\pi_n(-1)^2}
 \int\widetilde\pi_n^2\,d\widetilde\sigma
=\frac43\Lambda_n(\widetilde\sigma,-1)>0.
}
\tag{4.9}
\]

The same completion proof applies at -1, now with q-f=(1+t)v.

The finite determinant and Wronskian proofs apply without alteration:
they use rational moments, positivity, and
dnu_tilde=(1-t)dmu_tilde. In particular, with the corresponding
Hankel and difference determinants,

\[
\widetilde r_{n+1}^+-\widetilde r_n^+
=\frac{\widetilde\Delta_{n+1}^2}
       {\widetilde S_n\widetilde S_{n+1}}>0.
\tag{4.10}
\]

### 4.4 The same global real scales

Write h_tilde_n^nu=int pi_tilde_n^2 dnu_tilde. The factor (1+t)g(t)
is continuous and bounded above and below by
positive constants on [0,1]. It equals 1/2 at t=1. The generic
polynomial norm and Chebyshev arguments in the global spine therefore
apply to these measures. They give

\[
(\widetilde h_n^\nu)^{1/n}\longrightarrow\frac1{16},
\quad
\widetilde\pi_n(1)^{1/n}\longrightarrow\frac14,
\quad
|\widetilde\pi_n(-1)|^{1/n}\longrightarrow\frac{\rho}{4},
\]
\[
\widetilde\Delta_n^{1/n^2}\longrightarrow\frac14,
\quad
\widetilde S_n^{1/n^2}\longrightarrow\frac14,
\qquad \rho=3+2\sqrt2.
\tag{4.11}
\]

For completeness, the application uses only the following chain:
comparison with a positive multiple of (1-t)^2 and the monic
Chebyshev upper test gives the norm rate 1/16; the endpoint
minimum (4.6), together with the polynomial sup-norm estimate, gives
the endpoint evaluation rate 1/4; the exterior Chebyshev bound and
the same norm estimate give
Lambda_n(sigma_tilde,-1)^(1/n)->rho^(-2), hence the exterior evaluation
rate rho/4. Multiplication of monic norms gives the determinant rate.
All hypotheses of these generic arguments have just been verified.

Thus the reflected error also has the same exact geometric root rate

\[
\bigl(x_{\rm tilde}-\widetilde r_n^-\bigr)^{1/n}
\longrightarrow\rho^{-2}.
\tag{4.12}
\]

Nevertheless, if q_tilde_n^+ and q_tilde_n^- are the reduced
denominators of the two rational readouts, positivity and the rational
target 889/744 imply

\[
\boxed{
\widetilde q_n^\pm
\bigl(x_{\rm tilde}-\widetilde r_n^\pm\bigr)
\ge\frac1{744}.
}
\tag{4.13}
\]

Indeed, multiplying the difference by 744*q_tilde_n^pm produces a
positive integer. The original denominators therefore cannot be
o(n^4), and the reflected denominators have lower exponential root
at least rho^2.

### 4.5 Exact scope of the countermodel

The construction preserves:

- positivity and rational moments;
- nu-mass 1 and sigma-mass equal to 3/4 of mu-mass;
- both exact Christoffel error identifications for the same target;
- the strict beta enclosure and the resulting n^(-4) limit;
- the monic norm, endpoint, exterior, and Hankel determinant root scales;
- the exact generic positive determinant Wronskian.

It does not preserve the full reciprocal-cube moment sequence, its
specific primitive-leading-coefficient divisibility, or its prime
congruences. For example, a direct use of (4.2) with one additional
factor t gives

\[
\int t\,d\widetilde\nu
=\frac{17}{62}\frac{37}{240}
+\frac{45}{62}\frac{19}{160}
=\frac{3823}{29760}
\ne\frac18.
\]

The countermodel therefore rules out a generic implication from the
listed real and finite orthogonal-polynomial properties to
irrationality. It does not rule out an argument exploiting the actual
cube moments.

## 5. What remains for the actual family

For the original readout, the precise reduced-form target is (1.2).
For the shifted receiver, the remaining target is actual cofinal
occurrence of (3.2). These are different sufficient arithmetic routes;
a large reduced denominator does not by itself prevent a residue
certificate from passing.

For the reflected actual readout, the proved error root rate is
rho^(-2). An independently proved reduced-denominator bound with
limsup q_reflected_n^(1/n)<rho^2 would suffice for a small-form argument.
No such bound follows from the present global theory. The actual
unreduced reflected form instead satisfies the lower root bound

\[
\liminf(J_n^-)^{1/n}\ge\frac{16}{\rho}>1.
\]

This is an obstruction for that unreduced normalization, not a theorem
about the reduced gcd.

The current exact positive Wronskian, coefficient growth, and
Christoffel asymptotics identify where arithmetic cancellation must
enter. They neither manufacture that cancellation nor force the
selected fractional parts away from integers. Any closure proof still
needs an additional theorem derived from the actual reciprocal-cube
structure.

