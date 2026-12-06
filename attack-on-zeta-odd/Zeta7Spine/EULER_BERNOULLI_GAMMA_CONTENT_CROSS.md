# Euler--Bernoulli cross-inference through a fixed Gamma law and primitive content

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: new paper derivation and read-only comparison of pinned project sources.

This note connects the actual Euler--Hankel and Bernoulli rational-pole
constructions. It proves a common Gamma-integral representation and an exact
primitive-content/resultant formulation of the Euler adjacent-root admission.
The two positive measures, their finite approximation spaces, and their
arithmetic denominators remain distinct.

No cofinal arithmetic recovery is supplied. The new identities below have not
been executed in Lean. Existing native evidence retains the exact scope of its
recorded source, request, worker, and target.

## 1. The common Gamma measure and the actual Euler moments

Let

\[
d\sigma(s)=\frac{s^6e^{-s}}{720}\,ds,\qquad s>0.
\tag{G1}
\]

The Gamma integral gives

\[
\int d\sigma=1,\qquad
\int e^{-a s}\,d\sigma(s)=(1+a)^{-7}\quad(a\ge0),
\qquad
\int s^{-1}\,d\sigma(s)=\frac16.
\tag{G2}
\]

These are the same positive-rate Gamma integrals used by the constructed
Euler enclosure. Put

\[
y(s)=\frac{1-e^{-s}}2,\qquad 0<y(s)<\frac12.
\]

The actual rational Euler endpoints \(L_J\) satisfy

\[
\boxed{
E_J:=\zeta(7)-L_J
=\frac{64}{63}\int
\frac{y(s)^J}{1+e^{-s}}\,d\sigma(s).
}
\tag{G3}
\]

Indeed, this is precisely the source identity
\(\texttt{eulerError\_moment\_readout}\), with its definitions of
weight, attenuation, and etaKernel expanded. In particular \(L_0=0\),
so the \(J=0\) case represents \(\zeta(7)\) itself.

The Euler moment measure is thus the pushforward under \(s\mapsto y(s)\)
of the positive finite measure
\[
\frac{64}{63(1+e^{-s})}\,d\sigma(s).
\]
Its support is \([0,1/2]\), with positive mass on every open subinterval
of \((0,1/2)\). Its total mass is \(\zeta(7)\), not one.

## 2. The Bernoulli measure is an explicit positive transform of the same law

Retain the actual Bernoulli measure from the rational-pole construction:

\[
g(y)=\frac1{e^{2\pi y}-1},\qquad
w_7(y)=\frac{y^7g^{(6)}(y)}{360},
\qquad
\mu(R)=\int_0^\infty R(y^2)w_7(y)\,dy.
\tag{G4}
\]

For \(y>0\), differentiating the locally uniformly convergent exponential
series gives

\[
g^{(6)}(y)=(2\pi)^6
\sum_{n\ge1}n^6e^{-2\pi n y}.
\tag{G5}
\]

Every term is positive. Substitute \(s=2\pi n y\) separately in each
summand. The coefficient is
\[
\frac{(2\pi)^6n^6}{360(2\pi n)^8}
=\frac1{1440\pi^2n^2}.
\]
Since \(s^7e^{-s}ds=720s\,d\sigma(s)\), this proves

\[
\boxed{
\mu(R)=
\frac1{2\pi^2}\int_0^\infty
s\sum_{n\ge1}\frac1{n^2}
R\!\left(\frac{s^2}{4\pi^2n^2}\right)d\sigma(s).
}
\tag{G6}
\]

For nonnegative measurable \(R\), (G6) is an equality in
\([0,\infty]\), justified by Tonelli. The finite signed version holds for
every \(R\) of polynomial growth on \([0,\infty)\):
\[
|R(t)|\le C(1+t)^M
\quad(t\ge0),
\]
with some integer \(M\ge0\). In fact
\[
s\sum_{n\ge1}\frac1{n^2}
\left|R\!\left(\frac{s^2}{4\pi^2n^2}\right)\right|
\le C' s(1+s^{2M})\sum_{n\ge1}n^{-2},
\]
and the right side is integrable under \(\sigma\). This proves absolute
summability and integrability before interchanging sum and integral.

Every rational function in the retained construction has this property:
its denominator is a product of \(t+j^2\) with \(j>0\), so it has no pole
on \([0,\infty)\); it is bounded near zero and has at most polynomial
growth at infinity. This includes \(Wp^2/D\), its shifted version,
ordinary polynomial arguments, and all simple-pole terms.

### Recovering the actual rational Bernoulli moments

For \(R(t)=t^k\), equation (G6) and the Gamma moment formula give

\[
\mu(t^k)
=\frac{(2k+7)!\,\zeta(2k+2)}
{360(2\pi)^{2k+2}}.
\]

Euler's even-zeta identity then gives exactly

\[
\boxed{
\mu(t^k)
=(-1)^kB_{2k+2}
\frac{(2k+7)!}{720(2k+2)!}.
}
\tag{G7}
\]

This is the project's existing polynomial normalization, with no change
of scalar factor or sign. In particular \(\mu(1)=7/12\).

## 3. The actual harmonic pole identity follows from a coth kernel

Fix an integer \(j\ge1\). Applying (G6) to \(R(t)=(t+j^2)^{-1}\)
gives the nonnegative kernel

\[
\frac{s}{2\pi^2}\sum_{n\ge1}
\frac1{s^2/(4\pi^2)+j^2n^2}.
\]

The classical partial-fraction identity
\[
\coth z=\frac1z+
2z\sum_{n\ge1}\frac1{z^2+\pi^2n^2}
\]
at \(z=s/(2j)>0\) shows that this kernel equals
\[
\frac1{2j}\coth\!\left(\frac{s}{2j}\right)-\frac1s.
\]
The identity is stated in [NIST DLMF, equation 4.36.3][coth].
Thus

\[
\boxed{
\mu\!\left(\frac1{t+j^2}\right)
=\int\left[
\frac1{2j}\coth\!\left(\frac{s}{2j}\right)-\frac1s
\right]d\sigma(s).
}
\tag{G8}
\]

The sum representation already proves integrability: \(R\le j^{-2}\)
and \(\mu(1)<\infty\). The following separated evaluation is also
absolutely legitimate. Using
\[
\coth(s/(2j))=1+\frac2{e^{s/j}-1},
\]
Tonelli and (G2) give
\[
\begin{aligned}
\int\frac{d\sigma(s)}{e^{s/j}-1}
&=\sum_{n\ge1}\int e^{-ns/j}\,d\sigma(s)\\
&=\sum_{n\ge1}(1+n/j)^{-7}\\
&=j^7\sum_{m=j+1}^{\infty}m^{-7}\\
&=j^7\bigl(\zeta(7)-H_j^{(7)}\bigr).
\end{aligned}
\]
The series is finite, and \(\int s^{-1}d\sigma=1/6\). Therefore

\[
\boxed{
\mu\!\left(\frac1{t+j^2}\right)
=j^6\bigl(\zeta(7)-H_j^{(7)}\bigr)
+\frac1{2j}-\frac16.
}
\tag{G9}
\]

Equations (G7) and (G9), followed by polynomial division and simple
partial fractions, identify the entire retained rational functional:

\[
\mu_{\zeta(7)}(R)=\mu(R).
\tag{G10}
\]

This supplies an alternative on-paper derivation of the analytic
rational-pole identification through the same Gamma core used by the
Euler construction. It avoids needing a new identification of the
Euler and Bernoulli measures. A Lean adapter would still have to prove
the sum/integral interchange, change of variables, even-zeta step,
and coth partial fractions in its own exact environment.

## 4. One fixed Gaussian-plus-discrete probability law

There is a normalized version of (G6) that is useful for the project's
fixed-law viewpoint.

Let \(S\) have Gamma shape \(8\), rate \(1\), with density
\[
\frac{s^7e^{-s}}{5040}\,ds.
\]
Let \(N\) be independent of \(S\), with
\[
\mathbb P(N=n)=\frac6{\pi^2n^2},\qquad n=1,2,\ldots.
\]
The masses sum to one by \(\zeta(2)=\pi^2/6\).
Since the Gamma-8 density is \(s/7\) times the Gamma-7 density,
(G6) becomes

\[
\boxed{
\frac{12}{7}\mu(R)
=\mathbb E\,
R\!\left(\frac{S^2}{4\pi^2N^2}\right).
}
\tag{G11}
\]

Thus \((12/7)\mu\) is exactly the law of
\[
T=\left(\frac{S}{2\pi N}\right)^2.
\]
The identity holds for nonnegative measurable \(R\) and for the
polynomial-growth signed class already justified above.

One can realize \(S\) from a fixed sixteen-dimensional standard Gaussian:
if \(G_1,\ldots,G_{16}\) are independent \(N(0,1)\) variables, then
\[
S=\frac12\sum_{a=1}^{16}G_a^2
\]
has the displayed Gamma-8 law. For example, each term \(G_a^2/2\)
has Laplace transform \((1+\lambda)^{-1/2}\); independence gives
\((1+\lambda)^{-8}\), the Gamma-8 transform. Equivalently this is the
usual chi-square-16 radial density after division by two.

The Gaussian law, the discrete law, and the map to \(T\) are independent
of \(K\), \(j\), the numerator, the pole set, and the test polynomial.
Both constructions can be read under this very same product law:
the Gamma-7 density in (G3) is \(7/s\) times the Gamma-8 density.
Consequently

\[
\boxed{
E_J=\frac{64}{9}\,
\mathbb E\left[
\frac{y(S)^J}{S(1+e^{-S})}
\right].
}
\tag{G11a}
\]

The Euler readout ignores \(N\). Its integrability is immediate from
\(0<y(S)<1/2\) and
\(\mathbb E[S^{-1}]=1/7\) under Gamma-8. Thus (G11) and (G11a)
are two exact positive readouts on one fixed Gaussian-plus-discrete
probability space. They do not equate finite polynomial spaces:
the Euler functions involve \(y(S)\), while the Bernoulli functions
involve \(S^2/(4\pi^2N^2)\).

For the retained rational-polynomial arguments,

\[
\boxed{
\mu_{\zeta(7)}\!\left(\frac{Wp^2}{D}\right)
=\frac7{12}\,
\mathbb E\left[\frac{W(T)p(T)^2}{D(T)}\right].
}
\tag{G12}
\]

If \(W(t)>0\) and \(D(t)>0\) on \(t>0\), and \(p\) is a nonzero real
polynomial, then the expectation is strictly positive. Conditional on
\(N=1\), which has positive probability, \(T\) has a positive density
on every open interval in \((0,\infty)\). A nonzero polynomial has only
finitely many zeros, so the positive integrand is nonzero on an interval.
The same argument applies after inserting the factor \(T\).

Consequently this law supplies the actual strict Gram positivity on
paper for every fixed retained numerator and pole family. It does not
provide an estimate of primitive coefficient content, reduced rational
denominators, or an arithmetic recovery rate. No random sample or
zero-probability argument is being used to infer a pointwise irrationality
statement.

## 5. The same finite rank-one theorem serves both one-pole routes

For a finite real symmetric positive-definite matrix \(H\) and a
nonzero real vector \(u\), the published generic matrix edge states

\[
\min_{u^{\mathsf T}a=1}a^{\mathsf T}Ha
=\frac1{u^{\mathsf T}H^{-1}u},
\qquad
\det(H+\tau uu^{\mathsf T})
=\det H\bigl(1+\tau u^{\mathsf T}H^{-1}u\bigr).
\tag{G13}
\]

Both statements are independent of the measure that constructed \(H\).

For the Euler route,
\[
H_{J,m}=(E_{J+i+l})_{0\le i,l\le m},\qquad
u=(1,\ldots,1)^{\mathsf T},
\]
and the rational pencil is
\[
[X-L_{J+i+l}]
=H_{J,m}+(X-\zeta(7))uu^{\mathsf T}.
\]
Its rational root therefore has exact positive error
\[
\zeta(7)-\rho_{J,m}
=\frac1{u^{\mathsf T}H_{J,m}^{-1}u}.
\tag{G14}
\]

For the Bernoulli one-pole route, take \(j\ge1\), \(n\ge1\),
\(W=1\), \(D=t+j^2\), and
put \(z=-j^2\), \(v_n(z)=(1,z,\ldots,z^{n-1})^{\mathsf T}\).
The actual Gram pencil satisfies
\[
G_n(X)=G_n(\zeta(7))
+j^6(X-\zeta(7))v_n(z)v_n(z)^{\mathsf T}.
\]
The same generic edge gives
\[
\zeta(7)-\ell_n
=\frac1{j^6v_n(z)^{\mathsf T}G_n(\zeta(7))^{-1}v_n(z)}.
\tag{G15}
\]
The shifted Gram pencil has update coefficient \(-j^8\), giving
\[
u_n-\zeta(7)
=\frac1{j^8v_n(z)^{\mathsf T}
G_n^{(1)}(\zeta(7))^{-1}v_n(z)}.
\tag{G16}
\]

These are exactly the Christoffel minima in the existing one-pole note.
The generic matrix theorems can be reused once the corresponding actual
moment identification and strict positivity have been supplied formally.
The native Euler moment theorem itself does not identify the Bernoulli
Gram entries. The transform (G6)--(G10) specifies that missing adapter.

For several distinct Bernoulli poles the parameter update has higher
rank and signed weights. The rank-one formulas (G15)--(G16) are not
asserted for that multipole pencil.

## 6. The Euler arithmetic admission is a primitive-content/resultant condition

Fix \(J,m\), and abbreviate the two actual affine rational Euler pencils by
\[
\Phi_i(X)=s_iX+b_i,\qquad s_i>0,\qquad
\rho_i=-b_i/s_i,
\]
where \(i=0\) means \((J,m)\), and \(i=1\) means \((J+1,m)\).
The constructed adjacent enclosure gives
\[
\rho_1<\zeta(7)\le2\rho_1-\rho_0,
\qquad \delta:=\rho_1-\rho_0>0.
\tag{G17}
\]

Choose any positive integers \(c_i\) clearing the two coefficients:
\[
P_i(X)=c_i\Phi_i(X)=A_iX+B_i\in\mathbb Z[X],
\qquad A_i=c_is_i>0.
\]
Let
\[
g_i=\gcd(A_i,|B_i|)>0,\qquad
\Delta=B_0A_1-B_1A_0=A_0A_1\delta>0.
\tag{G18}
\]
Here \(\Delta=|\operatorname{Res}(P_0,P_1)|\).
Reducing the fraction \(-B_1/A_1\) gives
\[
\operatorname{den}(\rho_1)=A_1/g_1.
\]
Consequently

\[
\boxed{
\operatorname{den}(\rho_1)(\rho_1-\rho_0)
=\frac{\Delta}{A_0g_1}.
}
\tag{G19}
\]

For every positive integer denominator bound \(B\), the existing finite
Euler checker is therefore exactly

\[
\boxed{
B\,\operatorname{den}(\rho_1)\delta<1
\quad\Longleftrightarrow\quad
B\Delta<A_0g_1.
}
\tag{G20}
\]

Thus the existing one-input \(\texttt{AdjacentAdmission}\) is equivalent to
unboundedness, over \(J,m\), of the explicit positive rational quantity

\[
\boxed{
\mathcal C_{J,m}
=\frac{A_0g_1}{|\operatorname{Res}(P_0,P_1)|}.
}
\tag{G21}
\]

This quantity does not depend on the chosen clearing integers. Multiplying
\(P_0\) by a positive integer \(a\) and \(P_1\) by a positive integer \(b\)
multiplies its numerator and denominator by \(ab\); arbitrary clearings
can be compared through a common multiple.

There is also an exact prime decomposition
\[
\log\mathcal C_{J,m}
=\sum_p
\left[v_p(A_0)+v_p(g_1)-v_p(\Delta)\right]\log p.
\tag{G22}
\]
Only finitely many terms are nonzero. The summands may have either sign.
Equation (G22) puts the Euler admission into the same coefficient-content
and resultant language used for the Bernoulli one-pole endpoints.
It does not identify their individual contents or transfer a valuation
bound between the two distinct polynomial families.

No growth of \(\mathcal C_{J,m}\) is proved here. The exact equivalence in
(G21) is with the Euler route's sufficient arithmetic admission, not with
irrationality itself.

## 7. A matching variational growth formulation

Set
\[
\kappa_i=u^{\mathsf T}H_{J+i,m}^{-1}u>0,
\qquad q_1=\operatorname{den}(\rho_1).
\]
The Euler support \(0<y<1/2\) yields the existing half-contraction
of root errors, so \(\kappa_1\ge2\kappa_0\). Equations (G14) and (G17)
give
\[
\delta=\kappa_0^{-1}-\kappa_1^{-1}.
\]
Therefore
\[
\frac1{2\kappa_0}\le\delta<\frac1{\kappa_0},
\qquad
\boxed{
\frac{\kappa_0}{q_1}
<\mathcal C_{J,m}
\le\frac{2\kappa_0}{q_1}.
}
\tag{G23}
\]

In particular the adjacent admission is equivalently unboundedness of
\(\kappa_0/q_1\). This explicitly compares the actual inverse-Gram
growth with the actual reduced denominator. Growth of \(\kappa_0\)
alone does not prove this comparison.

The finite checker (G20) remains rational and exactly decidable.
The real inverse-Gram expression explains its analytic meaning;
it does not replace the exact rational certificate by a sampled or
numerically estimated energy.

## 8. Transfer map and evidence boundary

The exact transfers obtained here are:

| Published project input | Transfer supplied by this note | Remaining formal or arithmetic work |
|---|---|---|
| Positive Gamma integral used by Euler moments | Common transform (G6), actual Bernoulli moments (G7), harmonic pole identity (G9) | Formal sum/integral, coth, and even-zeta adapter |
| Generic positive quadratic minimum and rank-one determinant | Bernoulli one-pole Christoffel formulas (G15)--(G16) | Actual Bernoulli positive Gram provider in Lean |
| Native Euler adjacent enclosure and finite checker | Exact primitive-content/resultant checker (G20) | Formal integer clearing/gcd adapter |
| Actual inverse-Gram error formula and half-contraction | Equivalent growth condition (G23) | Prove its unbounded arithmetic supply |
| Fixed-law measure viewpoint | Gaussian-plus-discrete representation (G11)--(G12) | No arithmetic recovery follows from the law alone |

The inspected Euler evidence record reports a native work pass for the
actual variational adapter and one-input receiver at source
\(\texttt{e69c4083e092def1318ac7479bf0061af504f8cb}\), request
\(\texttt{zeta7-ax02-variational-e69c4083-e07-r1}\), worker
\(\texttt{leaner-e-07}\), target
\(\texttt{+OddZetaConditional.Zeta7EulerVariationalWorkCheck:leanArts}\).
Its terminal receipt records build exit zero, and its ordinary receiver's
printed dependencies are \(\texttt{propext}\),
\(\texttt{Classical.choice}\), and \(\texttt{Quot.sound}\).

This is published evidence for that distinct Euler target. It does not
promote the twenty Zeta7Spine requests, whose recorded native results are
UNKNOWN, or the new paper identities in this note. No CI/runtime endpoint
was queried to make this comparison.

No Lean, Lake, kernel execution, numerical pilot, explicit hashing,
random experiment, source publication, or new native request was performed
in preparing this note. Final certification, database admission, and
unconditional irrationality are not claimed.

Independent static review by the zeta3 cross-inference worker checked the
change-of-variables constants in (G6)--(G12), including the Gamma-8
normalization \(12/7\) and the Euler factor \(64/9\), and the exact
content and inverse-Gram identities (G19)--(G23). The review found no
substantive defect. Its minor clarification of the individual Gaussian
Laplace transform is incorporated above. This review is a paper check,
not native Lean evidence.

## Sources

All project sources below were inspected at
\(\texttt{1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf}\).

- [Euler Gamma integral and geometric enclosure][euler-enclosure].
- [Constructed actual Euler moment model][euler-moments].
- [Constructed actual Euler variational model][euler-variational].
- [Actual adjacent-root identities and checker][euler-adjacent].
- [One-input Euler structural closure][euler-closure].
- [Published source-bound native Euler evidence][euler-evidence].
- [Generic positive quadratic minimum][quadratic].
- [Generic positive rank-one determinant][rankone].
- [Actual sparse Bernoulli rational-pole normalization][bernoulli].
- [Existing one-pole widths, Christoffel errors, and primitive-content discussion][onepole].

[coth]: https://dlmf.nist.gov/4.36.E3
[euler-enclosure]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerEnclosure.lean
[euler-moments]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerMomentConstruction.lean
[euler-variational]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean
[euler-adjacent]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerAdjacent.lean
[euler-closure]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta7EulerStructuralClosure.lean
[euler-evidence]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json
[quadratic]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/PositiveQuadraticMinimum.lean
[rankone]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/PositiveRankOneDeterminant.lean
[bernoulli]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-snipa/AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt
[onepole]: https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta-odd/Zeta7Spine/ONE_POLE_WIDTH_AND_SEEDS.md
