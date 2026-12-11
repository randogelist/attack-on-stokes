# Uniform rational zeta seeds with a finite certificate interface

Status: mathematical derivation with independent review. These are exact
finite formulas and paper bounds; no new Lean verification is asserted.

## 1. Rational endpoints from a finite geometric remainder

Use the actual Euler endpoints L_J^(r) and a_r=1-2^(1-r). For integer
r >= 2 and integers J, ell >= 0, define
\[
B_{J,\ell}^{(r)}=\sum_{h=0}^{J}(-1)^h\binom Jh
 \frac1{(\ell+h+1)^r}.
\]
The Gamma integral of an inverse power gives
\[
B_{J,\ell}^{(r)}=\frac1{\Gamma(r)}
 \int_0^1(-\log x)^{r-1}x^\ell(1-x)^J\,dx>0. \tag{1}
\]
Thus each B is positive rational despite its alternating finite expression.

Define the rational seed and positive rational width
\[
A_{J,M}^{(r)}=L_J^{(r)}+
 \frac{2^{-J}}{a_r}\sum_{\ell=0}^{M-1}(-1)^\ell B_{J,\ell}^{(r)},
\qquad U_{J,M}^{(r)}=\frac{2^{-J}}{a_r}B_{J,M}^{(r)}. \tag{2}
\]
The identity
\[
\frac1{1+x}=\sum_{\ell=0}^{M-1}(-x)^\ell
              +\frac{(-x)^M}{1+x}
\]
and the exact Euler error integral give
\[
\boxed{(-1)^M(\zeta(r)-A_{J,M}^{(r)})
=\frac{2^{-J}}{\Gamma(r)a_r}
 \int_0^1\frac{(-\log x)^{r-1}x^M(1-x)^J}{1+x}\,dx>0.} \tag{3}
\]
For even M, this is a strict rational enclosure:
\[
\boxed{A_{J,M}^{(r)}<\zeta(r)<A_{J,M+1}^{(r)}
=A_{J,M}^{(r)}+U_{J,M}^{(r)}.} \tag{4}
\]
Both endpoints can be constructed without knowing a zeta value.

An equivalent interface uses only the existing Euler endpoints:
\[
\boxed{A_{J,M}^{(r)}=(-1)^M
 \sum_{j=0}^{M}(-2)^j\binom MjL_{J+j}^{(r)}.} \tag{5}
\]
To prove (5), the coefficients sum to one after the outside sign.
The inner sum applied to the errors multiplies their integrand by
(1-2y)^M=x^M; the outside sign gives (-1)^M*x^M. This is exactly
the signed error in (3).

For d_J=L_(J+1)-L_J, the first corrected lower seed and its width are
\[
A_{J,2}=L_J+4d_{J+1},\qquad
U_{J,2}=2d_J-8d_{J+1}+8d_{J+2}>0. \tag{6}
\]
The integral proves positivity of the cancelling expression for U.

## 2. Uniform analytic bounds

The formulas remain analytic identities for real r >= 2, although
rationality of the endpoints here is asserted only for integer r.
Discarding (1-x)^J in (1) gives
\[
0<U_{J,M}^{(r)}\le\frac{2^{1-J}}{(M+1)^r}
\le\frac{2^{1-J}}{(M+1)^2}. \tag{7}
\]
For J,M > 0, the measure
\[
\frac{(-\log x)^{r-1}}{\Gamma(r)}\,dx
\]
has total mass one on (0,1). Its integral of x^M(1-x)^J is bounded
by the maximum of that function. Therefore
\[
\boxed{U_{J,M}^{(r)}\le
2^{1-J}\frac{M^M J^J}{(J+M)^{J+M}}.} \tag{8}
\]
This bound is uniform over the entire range r >= 2.

For even J=M, (4) and (8) give
\[
0<\zeta(r)-A_{J,J}^{(r)}<U_{J,J}^{(r)}\le2^{1-3J}.
\]
For a fixed largest endpoint index N=J+M, the right side of (8) is
minimized, in continuous proportions, at J/N=2/3. To see this, write
its logarithm as log(2)-N[H(t)+t*log(2)], t=J/N, where
H(t)=-t log(t)-(1-t)log(1-t). The strictly concave bracket has its
maximum log(3) at t=2/3. Hence the exact integer choice J=2M gives
\[
\boxed{U_{2M,M}^{(r)}\le2\,27^{-M}=2\,3^{-N}.} \tag{9}
\]
For every even M >= 2, A_(2M,M) is a rational lower seed at every
integer weight r >= 2. This optimizes the stated uniform maximum
bound, not the actual error, the rational denominator, or all possible
approximation methods.

At weight seven the seeds are near one. Indeed, zeta(7)>1+1/128,
zeta(7)<97/96, and 2/27^M <=2/729<1/128 for M>=2. Thus
\[
1<A_{2M,M}^{(7)}<97/96 \qquad(M\ge2\text{ even}). \tag{10}
\]
The upper zeta bound follows from
sum_(n>=3) n^(-7) < integral_2^infinity t^(-7)dt=1/384.

## 3. Positive finite formula and fixed-parameter asymptotics

There is a positive rational alternative to (1). For integer r >= 2,
let h_p denote the complete homogeneous symmetric polynomial. The
beta integral and its derivatives give
\[
B_{J,M}^{(r)}=\frac{J!M!}{(J+M+1)!}
 h_{r-1}\left(\frac1{M+1},\frac1{M+2},\ldots,
                         \frac1{M+J+1}\right). \tag{11}
\]
Specifically, differentiate J!/[a(a+1)...(a+J)] r-1 times at a=M+1
and divide by Gamma(r)=(r-1)!. This proves (11) without numerical
quadrature. The starting identity is
[DLMF 5.12.1](https://dlmf.nist.gov/5.12.E1).

For fixed integer r >= 2 and fixed M,
\[
U_{J,M}^{(r)}\sim\frac{M!}{\Gamma(r)a_r}
 \frac{2^{-J}(\log J)^{r-1}}{J^{M+1}}. \tag{12}
\]
This follows from (11), the factorial ratio, and the leading power of
the harmonic sum in h_(r-1). The absolute error in (3) has the same
asymptotic: its difference from U is bounded by U_(J,M+1), whose
ratio to U_(J,M) tends to zero. In particular, M=2 improves the
original Euler error by a factor asymptotic to 2/J^2. The bounds
(7)-(9), rather than (12), are the full-range uniform statements.

## 4. Exact finite denominator exclusion

For even M, reduce A_(J,M)^(r)=p/q with q>0. Let D be a positive
integer denominator budget. The finite rational test
\[
\boxed{Dq\,U_{J,M}^{(r)}\le1} \tag{13}
\]
excludes every representation zeta(r)=b/d with integers b,d and
1<=d<=D. If such a representation existed, (4) would give
\[
0<\frac{bq-pd}{dq}=\zeta(r)-A_{J,M}^{(r)}
<U_{J,M}^{(r)}\le\frac1{Dq}.
\]
The positive integer bq-pd is at least one, a contradiction.
The weak inequality in (13) is valid because the analytic upper
error estimate is strict.

An entirely integer interface is available. Put N=J+M,
ell_N=lcm(1,...,N+1), and
\[
H=(2^{r-1}-1)2^J\ell_N^r,\quad
n=H A_{J,M}^{(r)}\in\mathbb Z,\quad
W=H U_{J,M}^{(r)}\in\mathbb Z_{>0},\quad
g=\gcd(|n|,H).
\]
H clears every denominator in both (2) and the original L_J.
The seed's reduced denominator is q=H/g. Therefore (13) is exactly
\[
\boxed{D W\le g.} \tag{14}
\]
No numerical approximation occurs in this finite certificate. Its
acceptance still requires the actual integer inequality.

For the near-one weight-seven family (9), a convenient sufficient
test is
\[
\boxed{2Dq_M\le27^M,\qquad
q_M=\operatorname{den}(A_{2M,M}^{(7)}),\quad M\ge2\text{ even}.} \tag{15}
\]
Supplying such an M for every positive integer D would prove the
irrationality of zeta(7). The denominator bound in §6 rules out this cofinal supply.
The more precise test (13) can succeed even when the sufficient
uniform test (15) fails.

## 5. An explicit finite certificate

At r=7, J=0, M=2, the seed and width are exactly
\[
A_{0,2}^{(7)}=\frac{64}{63}\left(1-\frac1{2^7}\right)
=\frac{127}{126},\qquad
U_{0,2}^{(7)}=\frac{64}{63\cdot3^7}.
\]
The numerator and denominator of the seed are coprime. For D=17,
\[
17\cdot126\cdot U_{0,2}^{(7)}
=\frac{17\cdot128}{2187}=\frac{2176}{2187}<1.
\]
Together with (4), this excludes rational denominators at most 17
for zeta(7). It is a bounded paper certificate, not an irrationality
proof or a new native work pass. The example uses the unbalanced
choice J=0; the stronger uniform family (9) is a separate choice.

## 6. Scope and remaining arithmetic

The input is a finite integer tuple (r,J,M,D), with r>=2, J,M>=0,
D>=1, and M even.
It generates exact rational endpoints, a positive rational width,
and the integer gcd test (14). The analytic construction is uniform
in r. The reduced denominator and primitive content are not bounded
by the analytic construction.

For the actual reduced denominator, an ordinary-PNT argument now gives
the following bound for each fixed integer \(r\ge4\), uniformly over all
shapes with \(N=J+M\to\infty\) and \(q=\operatorname{den}(A_{J,M}^{(r)})\).

\[
\liminf\frac{\log(qU_{J,M}^{(r)})}{N}
\ge r-(r+1)\log\!\left(1+2^{1/(r+1)}\right)>0.
\]

The same bound holds for the product of \(q\) and the true absolute
error. At weight seven the lower bound is \(1.100744\ldots\).
Consequently only finitely many pairs can pass (13) even for \(D=1\),
and that finite set covers only bounded budgets. The example in §5
continues to pass for \(D=17\). The proof uses a binomial mixture to
identify primes that survive in the reduced denominator. [Proof, MZ-05](../../attack-on-zeta/calibration/MONTGOMERY_ODD_ZETA_IDENTITIES_B-TIER.txt)

This note supplies no new native request, compiler result, final
certification, database admission, or cofinal witness. The retained
twenty-four Zeta7Spine requests keep their existing evidence states.
