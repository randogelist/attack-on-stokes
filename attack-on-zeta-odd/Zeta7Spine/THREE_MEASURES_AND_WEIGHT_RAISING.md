# Three actual measures on one law, and what Bernoulli weight raising changes

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper synthesis of the two independently reviewed cross-notes.

Source-input gate: both cross-notes were published and read back exactly at
61290e558cd3df4d74e52a5c48e009181530e5ff before this synthesis publication.
The separate recovery closure is source-bound to
cee31586d2ebd0d418ff5ee5d9811bd15d3f482b; its two native results are UNKNOWN.

The reciprocal-seventh harmonic, Euler, and Bernoulli constructions admit
exact readouts on one fixed probability space. This transfers positive
integral identities. Their approximation spaces and rational denominators
remain different. In particular, multiplying an Euler readout by the
Bernoulli coordinate raises the odd-zeta weight, with an explicit rational
factor; it does not supply a closed operation on the original
\(\zeta(7)\)-only formulas.

## 1. One fixed Gamma-plus-discrete law

Let \(S\sim\operatorname{Gamma}(8,1)\), with density

\[
d\rho_8(s)=\frac{s^7e^{-s}}{5040}\,ds\qquad(s>0),
\]

and independently choose

\[
\mathbb P(N=n)=\frac6{\pi^2n^2},\qquad n\ge1.
\]

Put

\[
t(S)=e^{-S},\qquad y(S)=\frac{1-e^{-S}}2,
\qquad T=\left(\frac{S}{2\pi N}\right)^2.
\tag{T1}
\]

This is also one fixed Gaussian-plus-discrete law: take sixteen
independent standard real Gaussians \(G_a\), and set
\(S=\frac12\sum_{a=1}^{16}G_a^2\). The Laplace transform of each
\(G_a^2/2\) is \((1+\lambda)^{-1/2}\), so the sum has the displayed
Gamma-8 law.

The Gamma-7 law used by the source identities is

\[
d\rho_7(s)=\frac{s^6e^{-s}}{720}\,ds
=\frac7s\,d\rho_8(s).
\tag{T2}
\]

All three readouts below use the same \((S,N)\). The harmonic and Euler
readouts simply do not depend on \(N\).

### Harmonic moments

Let

\[
d\mu_H(t)=\frac{(-\log t)^6}{720(1-t)}\,dt,
\qquad 0<t<1.
\]

Changing variables \(t=e^{-s}\) gives, for every polynomial \(P\),

\[
\boxed{
\mu_H(P)=7\,\mathbb E\left[
\frac{P(e^{-S})}{S(1-e^{-S})}\right].
}
\tag{T3}
\]

In particular,

\[
\mu_H(t^j)=\zeta(7)-H_j^{(7)}.
\]

For the actual generic source root \(r_n=\texttt{determinantRoot}\;7\;n\),
the [reciprocal-seventh note][harmonic-note] proves

\[
\zeta(7)-r_n
=7\min_{\substack{\deg P\le n\\P(1)=1}}
\mathbb E\left[\frac{P(e^{-S})^2}{S(1-e^{-S})}\right],
\qquad n^{12}(\zeta(7)-r_n)\longrightarrow120.
\tag{T4}
\]

### Euler moments

Let \(\mu_E\) be the pushforward under \(s\mapsto y(s)\) of
\(64\,d\rho_7(s)/(63(1+e^{-s}))\). Its support is \([0,1/2]\).
The [actual Euler construction][euler-source] gives

\[
\boxed{
\mu_E(y^J)=E_J:=\zeta(7)-L_J
=\frac{64}{9}\,\mathbb E\left[
\frac{y(S)^J}{S(1+e^{-S})}\right],
\qquad L_J\in\mathbb Q.
}
\tag{T5}
\]

For its actual Euler Hankel root \(\rho_{J,m}\), the variational formula is

\[
\zeta(7)-\rho_{J,m}
=\min_{\substack{\deg Q\le m\\Q(1)=1}}
\int y^JQ(y)^2\,d\mu_E(y).
\tag{T6}
\]

### Bernoulli moments and rational poles

Let \(\mu_B\) be the actual Bernoulli functional identified in the
[Euler--Bernoulli cross-note][bernoulli-note]. Then

\[
\boxed{\mu_B(R)=\frac7{12}\,\mathbb E[R(T)].}
\tag{T7}
\]

This holds for nonnegative measurable \(R\), and for the signed
polynomial-growth class containing the retained rational-pole functions.
For integers \(k\ge0\) and \(j\ge1\), it gives the existing exact
normalizations

\[
\mu_B(T^k)=(-1)^kB_{2k+2}
\frac{(2k+7)!}{720(2k+2)!},
\]

\[
\mu_B\!\left(\frac1{T+j^2}\right)
=j^6\bigl(\zeta(7)-H_j^{(7)}\bigr)+\frac1{2j}-\frac16.
\tag{T8}
\]

The total masses are \(\mu_H(1)=\mu_E(1)=\zeta(7)\) and
\(\mu_B(1)=7/12\). The common underlying probability measure is fixed;
these weighted readouts are not the same measure.

The displayed integrals are finite. Near zero, the most singular harmonic
factor is of order \(S^{-2}\), integrable against the \(S^7\) Gamma-8
density. Euler readouts need only \(\mathbb E[S^{-1}]=1/7\).
Bernoulli polynomial-growth functions are controlled by finite positive
Gamma moments and \(N\ge1\).

## 2. An exact measure tilt, with different evaluation points

Push \(\mu_H\) forward under the affine map \(y=(1-t)/2\), and call
the resulting measure \(\overline\mu_H\). The two densities, expressed
using the same \(\rho_7\), are

\[
d\overline\mu_H\ \longleftrightarrow\quad
\frac{d\rho_7(s)}{1-e^{-s}},
\qquad
d\mu_E\ \longleftrightarrow\quad
\frac{64}{63}\frac{d\rho_7(s)}{1+e^{-s}}.
\]

Since \((1-e^{-s})/(1+e^{-s})=y/(1-y)\),

\[
\boxed{
d\mu_E(y)=\frac{64}{63}\frac{y}{1-y}\,
d\overline\mu_H(y).
}
\tag{T9}
\]

This is an exact positive change of weight on \((0,1/2)\), and the
affine change of variables preserves polynomial degree. It does not
preserve the evaluation constraint used by the actual determinants:

| Actual family | Polynomial variable and support | Evaluation constraint |
|---|---|---|
| Harmonic reciprocal-seventh | \(t\in[0,1]\), or \(y\in[0,1/2]\) | \(P(t=1)=1\), equivalently \(Q(y=0)=1\): support endpoint |
| Euler Hankel | \(y\in[0,1/2]\) | \(Q(y=1)=1\): exterior point |
| Bernoulli one-pole | \(T\in[0,\infty)\), with pole weight \((T+j^2)^{-1}\) | \(P(T=-j^2)=1\): exterior point |

Thus (T9) alone does not turn the harmonic \(n^{-12}\) estimate into an
Euler or Bernoulli estimate. The harmonic normalization at \(y=0\) is
at the support boundary; the Euler normalization at \(y=1\) is outside
its support. Moreover the tilt vanishes at \(y=0\), so there is no
uniform positive lower bound for its density ratio on the whole support.
The Bernoulli coordinate involves the additional discrete variable and
is not an affine polynomial coordinate change from either \(t\) or \(y\).

## 3. Multiplication by the Bernoulli coordinate raises odd-zeta weight

For every odd integer \(r\ge3\), define the corresponding Euler error

\[
E_J^{(r)}=
\frac1{1-2^{1-r}}
\int\frac{y(s)^J}{1+e^{-s}}\,d\rho_r(s),
\qquad
d\rho_r(s)=\frac{s^{r-1}e^{-s}}{(r-1)!}\,ds.
\tag{T10}
\]

It has the exact arithmetic form

\[
E_J^{(r)}=\zeta(r)-L_J^{(r)},\qquad L_J^{(r)}\in\mathbb Q.
\tag{T11}
\]

One direct finite expression is

\[
L_J^{(r)}=
\frac1{(1-2^{1-r})2^J}
\sum_{h=0}^J\binom Jh
\sum_{a=1}^h\frac{(-1)^{a-1}}{a^r}.
\tag{T12}
\]

To verify it, expand \((1-e^{-s})^J\), integrate the absolutely summable
geometric expansion of \((1+e^{-s})^{-1}\), and use
\(\eta(r)=(1-2^{1-r})\zeta(r)\). The coefficient of \(\eta(r)\) is
\(2^{-J}\sum_h\binom Jh=1\); the remaining finite terms are exactly
(T12). Thus \(E_J^{(7)}=E_J\) from (T5).

For every integer \(k,J\ge0\), the exact mixed-coordinate identity is

\[
\boxed{
\frac{64}{9}\,
\mathbb E\left[
\frac{T^k y(S)^J}{S(1+e^{-S})}\right]
=c_k E_J^{(2k+7)},
}
\tag{T13}
\]

where

\[
\boxed{
c_k=
\frac{64}{9}\frac{(2k+6)!}{7!}
\frac{\zeta(2k+2)}{\zeta(2)(2\pi)^{2k}}
\bigl(1-2^{-2k-6}\bigr)
=\frac{16}{945}(-1)^kB_{2k+2}
\frac{(2k+6)!}{(2k+2)!}
\bigl(1-2^{-2k-6}\bigr).
}
\tag{T14}
\]

In particular \(c_k\) is a positive rational number and

\[
\boxed{c_0=1,\qquad c_1=\frac{17}{18}.}
\tag{T15}
\]

The proof uses independence and two exact moment identities:

\[
\mathbb E[N^{-2k}]=\frac{\zeta(2k+2)}{\zeta(2)},
\qquad
s^{2k-1}d\rho_8(s)
=\frac{(2k+6)!}{7!}\,d\rho_{2k+7}(s).
\]

Insert these into the left side of (T13), and use (T10). The Bernoulli
expression in (T14) follows from the [even-zeta identity][even-zeta].
For example,
\(\zeta(4)/(\zeta(2)(2\pi)^2)=1/60\), so
\(c_1=(64/9)\cdot8\cdot(1/60)\cdot(255/256)=17/18\).
All interchanges are absolutely integrable: the case \(k=0\) uses the
finite negative first Gamma moment, and \(k>0\) uses finite nonnegative
Gamma moments.

For comparison, for integers \(k,j\ge0\), harmonic readouts obey the
companion identity

\[
7\mathbb E\left[
\frac{T^k e^{-jS}}{S(1-e^{-S})}\right]
=d_k\bigl(\zeta(2k+7)-H_j^{(2k+7)}\bigr),
\]

\[
d_k=\frac{(-1)^kB_{2k+2}(2k+6)!}{60(2k+2)!},
\qquad d_0=1,\quad d_1=\frac{14}{15}.
\tag{T16}
\]

The distinction between \(c_1\) and \(d_1\) is the different
\(1+e^{-S}\) and \(1-e^{-S}\) kernels, including the eta normalization.

## 4. The precise transfer limitation

The first nontrivial multiplication of an Euler readout gives

\[
\frac{64}{9}\mathbb E\left[
\frac{T y(S)^J}{S(1+e^{-S})}\right]
=\frac{17}{18}\zeta(9)-\frac{17}{18}L_J^{(9)}.
\tag{T17}
\]

Thus a mixed product with the Bernoulli polynomial coordinate has an
explicit formula involving the next odd zeta value. General \(T^k\)
raises it to \(\zeta(2k+7)\). This statement concerns the mixed Euler
or harmonic readouts; the pure Bernoulli moments \(\mu_B(T^k)\) in
(T8) remain rational.

No identity reducing the higher odd-zeta values to
\(\mathbb Q+\mathbb Q\zeta(7)\) has been supplied by this transform.
Consequently one cannot treat multiplication by \(T\) as a proved
endomorphism of the original \(\zeta(7)\)-only arithmetic space.
This is not a claim that \(\zeta(9)\) has been proved linearly independent
of \(1,\zeta(7)\); that stronger arithmetic assertion is not established
here.

The valid transfer is the common positive law, the exact change of
weight (T9), and the precise raised-weight formulas (T13)--(T16).
Obtaining actual primitive-content bounds still requires controlling
the rational coefficients of the selected determinant family.

An independent read-only review checked all three common-law formulas,
the measure tilt and evaluation geometry, the finite rational expression
(T12), both weight-raising constants, and the arithmetic scope. It found
no substantive defect. This is static mathematical review.

Mathematical preparation used no Lean, Lake, kernel execution, numerical
pilot, explicit hashing, or runtime/status read. Both earlier cross-notes
were left unchanged. This synthesis is a paper result and does not change
any recorded native admission status.

## 5. Cross-receiver identity and the Euler degree-escape obstruction

This section combines the two paper edges at source
`53199140f5c9db2f8189b155076d120b2cbd58f0` with the common-Gamma note's
resultant formulation. It supplies no new Lean declaration or native result.

Put \(\alpha=\zeta(7)\),
\(\varepsilon_{J,m}=\alpha-\rho_{J,m}>0\), and
\(\delta_{J,m}=\rho_{J+1,m}-\rho_{J,m}>0\) for the actual Euler roots.
Write \(\rho_{J+1,m}=p/q\) in lowest terms, with \(q>0\). The constructed
adjacent enclosure gives the explicit integer polynomial

\[
Q_{J,m}(X)=qX-p,\qquad
0<Q_{J,m}(\alpha)=q\varepsilon_{J+1,m}
\le q\delta_{J,m}.
\]

Thus \(Bq\delta<1\) supplies a degree-one rational-lattice certificate:
if \(\alpha=a/b\) with \(1\le b\le B\), then
\(bQ_{J,m}(\alpha)\) would be a strictly positive integer smaller than
one. Cofinal adjacent admission therefore enters the same integer-polynomial
irrationality receiver used by the reciprocal-seventh harmonic family.
Here \(m\) denotes Hankel order; the certificate's polynomial degree remains
one as \(m\) grows. No equality of the families' measures is required.

The two Euler arithmetic descriptions identify exactly the same quantity.
For cleared affine pencils \(P_i=A_iX+B_i\), \(A_i>0\), at these two
actual roots, put
\(g_i=\gcd(A_i,|B_i|)\). Since
\(|\operatorname{Res}(P_0,P_1)|=A_0A_1\delta\) and \(q=A_1/g_1\),
the common-Gamma note's statistic satisfies

\[
\boxed{
\mathcal C_{J,m}
=\frac{A_0g_1}{|\operatorname{Res}(P_0,P_1)|}
=\frac{g_{J+1,m}V_{J,m}}{U_{J,m+1}U_{J+1,m}}
=e^{\mathcal G_{J,m}}
=\frac1{q_{J+1,m}\delta_{J,m}}.
}
\]

The middle expression uses precisely the positive integer minors and
primitive gcd of the [arithmetic source, sections 7–8][degree-arithmetic]:
\(U_{J,r}=\det[Md_{J+i+j}]\),
\(V_{J,m}=\det[M(d_{J+i+j}-d_{J+i+j+1})]\), and
\(g_{J,m}=\gcd(P_{J,m},MV_{J,m})\), for a common positive clearing
integer \(M\) and that source's integer root numerator \(P_{J,m}\).
The valuation sum \(\mathcal G\) is the logarithm of this positive ratio.
Both descriptions are independent of their chosen clearings. Consequently
the finite test is exactly \(\mathcal C>B\), equivalently
\(\mathcal G>\log B\), and \(0<Q_{J,m}(\alpha)\le e^{-\mathcal G}\).
This identifies the arithmetic target; it does not prove its growth.

### Precisely excluded parameter paths

For **every sequence** of nonnegative integer pairs \((J_n,m_n)\) with
\(J_n\to\infty\) and \(m_n/J_n\to0\), the
[analytic source, sections 3–5][degree-analysis] proves
\(\log\delta_{J_n,m_n}/J_n\to-\log2\). The arithmetic source proves
\(\liminf\log q_{J_n+1,m_n}/J_n\ge(7/3)\log2\). Therefore

\[
\boxed{
\liminf_{n\to\infty}\frac{
\log(q_{J_n+1,m_n}\delta_{J_n,m_n})}{J_n}
\ge\frac43\log2>0.
}
\]

Thus \(\mathcal C\to0\) exponentially on every such path, and the test
eventually fails for every sequence of budgets \(B_n\ge1\). This includes
each fixed \(m\), and every bounded sequence of orders. Any certificates
with \(B_n\to\infty\) require \(m_n\to\infty\). Moreover there exist
\(c>0,J_0\) such that a successful test with \(J\ge J_0\) forces
\(m\ge cJ\). Neither linear-order sufficiency nor an obstruction for
bounded \(J\), growing \(m\), is proved. The original Chebyshev integer
test has the same sublinear-order obstruction.

### What a sharper prime estimate contributes here

For sufficiently large \(J\) with \(m<J/2\), the exact arithmetic estimate is

\[
\log q_{J,m}\ge7\left[
\vartheta(J)-\vartheta(J/2+m)-\log S_m(J)\right],
\qquad
S_m(J)=\sum_{k=0}^{m}2^k\binom mk\binom{J+m}{m-k}.
\]

Its source proves \(\log S_m(J)=o(J)\) when \(m=o(J)\).
**If additionally** \(\vartheta(x)=x+o(x)\), the prime interval contributes
\(J/2-o(J)\), strengthening the conclusion to

\[
\boxed{
\liminf\frac{\log(q_{J+1,m}\delta_{J,m})}{J}
\ge\frac72-\log2>0
\qquad(J\to\infty,\ m=o(J)).
}
\]

A separately supplied principal AHVR prime estimate
\(\psi(x)=x+O(\sqrt{x}\log^2(2x))\) implies this additional hypothesis
after removing higher prime powers. In this regime it strengthens the
obstruction. It supplies no primitive-content recovery. The bare
zero-statistic reconstruction statement is not substituted for that prime
estimate. The common probability law and degree-one receiver likewise do
not transfer this Euler obstruction to the distinct reciprocal-seventh
harmonic roots or identify their reduced denominators.

[degree-analysis]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md
[degree-arithmetic]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md

An independent read-only review of this additional section checked the exact
certificate and statistic identities, both degree-escape quantifiers, and
the conditional strengthened rate against the two pinned source proofs.
No concrete defect was found. This remains paper-level evidence.

## Sources

- [Reciprocal-seventh actual-family identity, exact bounds, and prime dilation][harmonic-note].
- [Euler--Bernoulli Gamma transform, exact arithmetic readouts, and primitive content][bernoulli-note].
- [Actual Euler Gamma enclosure at the pinned project commit][euler-source].
- [Actual Euler variational construction at the same commit][variational-source].
- [NIST DLMF 25.6.2: even-zeta/Bernoulli identity][even-zeta].

[harmonic-note]: https://github.com/randogelist/attack-on-stokes/blob/61290e558cd3df4d74e52a5c48e009181530e5ff/attack-on-zeta-odd/Zeta7Spine/RECIPROCAL_SEVENTH_CHRISTOFFEL_CROSS.md
[bernoulli-note]: https://github.com/randogelist/attack-on-stokes/blob/61290e558cd3df4d74e52a5c48e009181530e5ff/attack-on-zeta-odd/Zeta7Spine/EULER_BERNOULLI_GAMMA_CONTENT_CROSS.md
[euler-source]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerEnclosure.lean
[variational-source]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean
[even-zeta]: https://dlmf.nist.gov/25.6.E2
