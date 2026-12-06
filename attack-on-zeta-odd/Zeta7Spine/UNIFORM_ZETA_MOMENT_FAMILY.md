# Uniform zeta errors on the fixed probability law

Status: mathematical derivation with independent review. This note contains
no newly compiled Lean theorem and makes no irrationality claim.

## 1. Exact family and normalization

For real r > 1, set a_r = 1 - 2^(1-r), y(s) = (1-exp(-s))/2, and
\[
L_J^{(r)}=\frac1{a_r}\sum_{n=0}^{J-1}2^{-n-1}
  \sum_{h=0}^n(-1)^h\binom nh(h+1)^{-r},\qquad
E_J^{(r)}=\zeta(r)-L_J^{(r)}.
\]
The empty sum is zero. Integer r >= 2 gives rational L_J.
The classical alternating Mellin representation of zeta and a finite
geometric sum give
\[
E_J^{(r)}=\frac1{\Gamma(r)a_r}
 \int_0^\infty \frac{s^{r-1}y(s)^J}{e^s+1}\,ds
=\frac{2^{-J}}{\Gamma(r)a_r}
 \int_0^1\frac{(-\log x)^{r-1}(1-x)^J}{1+x}\,dx>0. \tag{1}
\]
The classical starting formula is
[DLMF 25.5.3](https://dlmf.nist.gov/25.5.E3). Equation (1) is the
finite Euler remainder obtained from it, rather than a new zeta identity.
Both integrals converge at their endpoints.

For every real r >= 2 and J >= 0,
\[
0<E_J^{(r)}<2^{1-J},\qquad
0<E_{J+1}^{(r)}<\tfrac12 E_J^{(r)}. \tag{2}
\]
Indeed, a_r >= 1/2 and the Gamma(r,1) expectation in (1) has integrand
y(S)^J/(1+exp(-S)). The factors satisfy 0 < y(S) < 1/2 and
0 < 1/(1+exp(-S)) < 1. The constant in (2) is independent of r.

The same bounds apply to the actual Euler-Hankel variational errors
\[
\varepsilon_{J,m}^{(r)}
=\min_{\deg Q\le m,\ Q(1)=1}\int y^JQ(y)^2\,d\mu_r(y),
\]
where mu_r is the pushforward of the positive measure in (1) at J=0.
The constant trial Q=1 gives the upper bound. Reusing the minimizer at
J gives strict half-contraction at J+1. Positivity follows because a
nonzero polynomial cannot vanish on the measure's full interval support.
These are uniform in both r >= 2 and the finite order m. The existing
actual-root identification must be retained when naming determinant roots.

## 2. All weights on the same fixed law

Retain independently
\[
S\sim\Gamma(8,1),\qquad
\Pr(N=n)=\frac1{\zeta(2)n^2},\qquad
T=\left(\frac S{2\pi N}\right)^2.
\]
The law does not depend on r, J, or a certificate budget. Define
\[
\mathcal L_{r,J}(F)=\frac{7!}{\Gamma(r)a_r}
\mathbb E\!\left[
 S^{r-8}F(T)\frac{y(S)^J}{1+e^{-S}}\right].
\]
For every integer k >= 0,
\[
\mathcal L_{r,J}(T^k)=c_{r,k}E_J^{(r+2k)},\qquad
c_{r,k}=\frac{\Gamma(r+2k)}{\Gamma(r)}
 \frac{\zeta(2k+2)}{\zeta(2)(2\pi)^{2k}}
 \frac{a_{r+2k}}{a_r}. \tag{3}
\]
This follows by independence, the exact N moment, and the change from
the Gamma8 density to the Gamma(r+2k) density. Near zero the resulting
integrand is bounded by an integrable multiple of s^(r+2k-1);
at infinity there is exponential decay. For integer r >= 2 the coefficient
is positive rational, by the even-zeta formula
[DLMF 25.6.2](https://dlmf.nist.gov/25.6.E2).

Checks include c_(7,1)=17/18 and
\[
c_{3,0}=1,\quad c_{3,1}=1/4,\quad
c_{3,2}=3/16,\quad c_{3,3}=17/64.
\]
Changing the integrable S weight reaches weight three on the fixed law.
Inverse integer powers of T are not a descending interface: E[N^(2m)]
diverges for every integer m >= 1. Also, c_(r,k) is a direct k-th moment;
one must not replace the N^(-2k) moment by a power of its first moment.

## 3. Strict log-convexity belongs to the normalized errors

Put M_J(r)=Gamma(r)*a_r*E_J^(r). Differentiation under (1), justified
locally in r by the integrable logarithmic factors and exponential decay,
gives
\[
\frac{d^2}{dr^2}\log M_J(r)
=\operatorname{Var}_{r,J}(\log S)>0. \tag{4}
\]
The normalized measure has positive density on all positive s, so the
variance is strict. In particular,
\[
\boxed{(E_J^{(7)})^2<\frac{340}{189}E_J^{(5)}E_J^{(9)}.} \tag{5}
\]
The factor is
\[
\frac{\Gamma(5)\Gamma(9)}{\Gamma(7)^2}
\frac{a_5a_9}{a_7^2}=\frac{28}{15}\frac{425}{441}
=\frac{340}{189}.
\]
The T-moment Cauchy inequality from (3) instead has factor 17/9.
Its extra factor 21/20 equals zeta(4)*zeta(8)/zeta(6)^2 and comes
from the independent N mixture.

For fixed r0 > 1, the sequence M_J(r0+2n) is the moment sequence of
the positive measure
\[
d\nu(x)=\tfrac12x^{r_0/2-1}
 \frac{y(\sqrt x)^J}{e^{\sqrt x}+1}\,dx.
\]
Every finite ordinary and shifted Hankel matrix is positive definite:
its quadratic form integrates a nonzero polynomial square against a
measure positive on every positive interval. This is the precise
uniform odd-weight positivity statement.

Do not remove the Gamma(r)*a_r normalization. For example,
\[
E_2^{(r)}=\tfrac14-\tfrac14\,2^{-r}+O(3^{-r}),
\]
as r tends to infinity, giving
\[
E_2^{(r)}E_2^{(r+4)}-(E_2^{(r+2)})^2
=-\tfrac9{256}\,2^{-r}+O(3^{-r})<0
\]
eventually. Raw error Hankel positivity is therefore false in general.

## 4. Positive mixed-weight linear forms

For 2 <= r < s, define
\[
D_J^{r,s}=E_J^{(r)}E_{J+1}^{(s)}
          -E_{J+1}^{(r)}E_J^{(s)}.
\]
Let K(u)=1/(exp(u)+1), lambda_r=1/(Gamma(r)*a_r), and, for 0<u<v,
\[
\Omega_{r,s}(u,v)=\lambda_r\lambda_s u^{r-1}v^{r-1}
 (v^{s-r}-u^{s-r})(y(v)-y(u))K(u)K(v)>0.
\]
Expansion of the two products and pairing the regions u<v and v<u gives
\[
D_J^{r,s}=\int_{0<u<v}[y(u)y(v)]^J\Omega_{r,s}(u,v)\,du\,dv.
\]
Consequently,
\[
\boxed{0<D_{J+1}^{r,s}<\tfrac14D_J^{r,s},\qquad
       D_J^{r,s}<2\,4^{-J}.} \tag{6}
\]
The second bound follows also by dropping the subtracted positive
product and applying (2). Both bounds are uniform over 2 <= r < s.
In particular E_J^(s)/E_J^(r) is strictly increasing with J.

Write d_(r,J)=L_(J+1)^(r)-L_J^(r)>0. For integer r and s,
\[
D_J^{r,s}=d_{r,J}\zeta(s)-d_{s,J}\zeta(r)
 +L_J^{(r)}L_{J+1}^{(s)}-L_{J+1}^{(r)}L_J^{(s)}. \tag{7}
\]
Thus (6) is a positive small linear form with rational coefficients;
the quadratic product of the two zeta values cancels exactly.
Equation (7) alone supplies no bound after primitive integer clearing.

## 5. Fixed-weight asymptotics and the 7-to-9 coefficient

Let h_p be the complete homogeneous symmetric polynomial of degree p,
with h_0=1. The beta product identity, differentiated p times, gives
\[
\frac1{p!}\int_0^1(-\log x)^p(1-x)^J\,dx
=\frac{h_p(1,1/2,\ldots,1/(J+1))}{J+1}.
\]
The starting beta identity is
[DLMF 5.12.1](https://dlmf.nist.gov/5.12.E1).
For fixed p, the generating function of h_p and the bounded higher
harmonic sums give h_p=(log J)^p/p!+O((1+log J)^(p-1)).
Sandwiching 1/(1+x) between 1-x and 1 therefore proves, for each fixed
integer r >= 2,
\[
E_J^{(r)}\sim\frac{2^{-J}(\log J)^{r-1}}{\Gamma(r)a_rJ},
\qquad
\frac{E_J^{(9)}}{E_J^{(7)}}\sim\frac3{170}(\log J)^2. \tag{8}
\]
These fixed-weight asymptotics are distinct from the fully uniform
bounds (2). In particular, at each fixed J, E_J^(r) tends to 2^(-J)
as r tends to infinity, so (8) is not uniform over all r >= 2.

## Scope

The common analytic family applies to even as well as odd integer weights.
Its positivity, contraction, and normalized moment identities do not give
reduced denominators, primitive contents, or a cofinal irrationality witness.
The fixed finite-dimensional Gamma law is an exact arithmetic readout;
it is not a construction of the open all-cell MMSM Gaussian providers.
