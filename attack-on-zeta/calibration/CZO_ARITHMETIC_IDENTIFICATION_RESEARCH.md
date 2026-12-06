# Arithmetic identification of CONJECTURE_ZETA_ODD

Date: 6 December 2026  
Source pin: `randogelist/attack-on-stokes@926f9d9a748fa7ed10087f834a2ff391873fc35b`  
Status: B-Tier mathematical derivations and source inspection. Native evidence for individual source modules is recorded separately. This note does not claim a native transport theorem or a proof of the conjecture.

## 1. What the frozen conjecture says

Fix \(k\ge1\), put \(s=2k+1\), and retain the literal canonical family

\[
L_{k,J}=\frac{2^{2k}}{2^{2k}-1}
\sum_{j<J}2^{-j-1}\sum_{r\le j}(-1)^r\binom jr(r+1)^{-s}.
\]

The root \(\rho_{k,J,n}\) is the existing rational root of the pencil
\(\det[X-L_{k,J+i+j}]_{0\le i,j\le n}\). Thus \(n\) is the degree index and the matrix dimension is \(n+1\). Write

\[
e_{k,J,n}=\zeta(s)-\rho_{k,J,n},\qquad
\delta_{k,J,n}=\rho_{k,J+1,n}-\rho_{k,J,n},\qquad
q_{k,J,n}=\operatorname{den}(\rho_{k,J,n}).
\]

The actual all-odd structural construction gives

\[
0<e_{k,J+1,n}\le\tfrac12e_{k,J,n},\qquad
\tfrac12e_{k,J,n}\le\delta_{k,J,n}<e_{k,J,n}.
\]

Define the positive rational cost

\[
\gamma_{k,J,n}=q_{k,J+1,n}\delta_{k,J,n}.
\]

`AttackOnZeta.CONJECTURE_ZETA_ODD` is exactly

\[
\forall k\ge1\;\forall B\in\mathbb N_{\ge1}\;
\exists J,n\in\mathbb N:\quad B\gamma_{k,J,n}<1.
\tag{CZO}
\]

This is a fixed-family arithmetic admission. It does not quantify over an arbitrary approximation sequence. Its analytic structure has been constructed separately in `OddZetaUniformStructuralClosure.canonicalStructuralProviders`; the public receiver `AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL` has only CZO as its hypothesis.

### Exact scalar identifications

For each fixed \(k\ge1\), the following are equivalent:

1. The \(k\)-instance of CZO.
2. \(\inf_{J,n}\gamma_{k,J,n}=0\).
3. \(\sup_{J,n}\gamma_{k,J,n}^{-1}=+\infty\).
4. With \(\sigma=1/(1+\gamma)\), \(\sup_{J,n}\sigma_{k,J,n}=1\).
5. With \(d=\gamma/(1+\gamma)\), \(\inf_{J,n}d_{k,J,n}=0\).
6. The arithmetic slopes \(m_{k,J,n}=\gamma_{k,J,n}^{-1/2}\) are cofinal in the positive reals.

The equivalences follow from positivity, the Archimedean property, and the displayed monotone transformations. Existing source declarations already supply the finite-threshold score and slope forms. These are **per-weight** assertions: a supremum over all \(k,J,n\) would allow one weight to supply every large value and would not recover CZO.

The conjecture does not prescribe a shared pair \(J,n\) for different weights. Finite arrays of pairs are sufficient: `ConjectureZetaOddCertificates.CONJECTURE_ZETA_ODD_IFF_DIAGONAL_CERTIFICATES` identifies CZO with certificates for the first \(N\) odd weights at budget \(N\), for every \(N\ge1\).

## 2. Primitive cross-numerators and the exact finite budget capacity

Suppress \(k,J,n\), and write successive roots in lowest terms as

\[
\rho_0=p_0/q_0<\rho_1=p_1/q_1,\qquad
\Delta=p_1q_0-p_0q_1\in\mathbb Z_{>0}.
\]

The existing cross-numerator identity is

\[
\gamma=q_1(\rho_1-\rho_0)=\frac{\Delta}{q_0}.
\tag{2.1}
\]

There is a useful further primitive identification. Put \(h=\gcd(q_0,q_1)\). Reducedness of both roots gives

\[
\gcd(\Delta,q_0)=\gcd(p_0q_1,q_0)=h,
\qquad
\gcd(\Delta,q_1)=\gcd(p_1q_0,q_1)=h.
\tag{2.2}
\]

Consequently, if \(a=q_0/h\), \(b=q_1/h\), and \(c=\Delta/h\), then

\[
\gamma=\frac ca\quad\text{in lowest terms},\qquad
\gcd(a,b)=\gcd(a,c)=\gcd(b,c)=1.
\tag{2.3}
\]

The largest natural denominator budget accepted by this one root pair is exactly

\[
\mathcal C(\rho_0,\rho_1)
=\left\lfloor\frac{q_0-1}{\Delta}\right\rfloor
=\left\lfloor\frac{a-1}{c}\right\rfloor.
\tag{2.4}
\]

Indeed \(B\Delta<q_0\) is equivalent to \(Bc<a\), hence to \(Bc\le a-1\). In particular CZO is equivalent to unbounded integer capacity \(\mathcal C\) in every fixed weight.

### A necessary denominator transition

A successful budget \(B\ge1\) forces

\[
\frac{q_0}{\gcd(q_0,q_1)}>B.
\tag{2.5}
\]

If \(q_0\mid q_1\), then \(a=1\), so \(\gamma=c\) is a positive integer. **Even budget 1 fails.** Thus it is not sufficient for denominators merely to grow: the old reduced denominator must contain enough prime-power content that disappears from the next reduced denominator.

More explicitly,

\[
\log a=\sum_p\max\{v_p(q_0)-v_p(q_1),0\}\log p.
\]

The exact cofinal target is that \(a/c\), not just \(a\), be unbounded. Large downward changes in denominator valuations are necessary, while growth of the primitive cross-numerator can still prevent admission.

A strong sufficient endpoint would be actual canonical pairs with \(\Delta=1\) and \(q_0\to\infty\). Then \(\gamma=1/q_0\) and \(\mathcal C=q_0-1\). This is a Farey-neighbor sufficient condition, not a claim that the canonical pairs satisfy it.

## 3. Uniform positive-minor and primitive-content identities

The existing seventh-zeta determinant identity extends to every fixed \(k\ge1\). Its proof uses the actual moment representation and finite determinant algebra, with no weight-seven identity.

Suppress \(k\), and set \(d_j=L_{j+1}-L_j\). The actual positive moment measure satisfies

\[
\zeta(s)-L_J=\int y^J\,d\mu_k(y),\qquad
d_J=\int y^J(1-y)\,d\mu_k(y),
\]

with full support in \((0,1/2)\). Define positive rational minors, including the empty determinant 1, by

\[
D_{J,r}=\det[d_{J+i+j}]_{i,j<r},\qquad
K_{J,r}=\det[d_{J+i+j}-d_{J+i+j+1}]_{i,j<r}.
\]

Positivity follows from the positive weights \(y^J(1-y)\) and \(y^J(1-y)^2\).

### Schur representation

For \(n\ge1\), let \(A=[d_{J+i+j}-d_{J+i+j+1}]_{i,j<n}\) and \(b=(d_J,\ldots,d_{J+n-1})^T\). The determinant-one change of basis

\[
e_0,\ e_1-e_0,\ \ldots,\ e_n-e_{n-1}
\]

changes the canonical pencil into

\[
\begin{pmatrix}X-L_J&-b^T\\-b&A\end{pmatrix}.
\]

Since \(A>0\), its Schur complement gives

\[
\rho_{J,n}=L_J+b^TA^{-1}b,
\qquad \operatorname{pencilSlope}(J,n)=K_{J,n}.
\tag{3.1}
\]

For \(n=0\), these read \(\rho_{J,0}=L_J\) and slope 1.

### Adjacent-minor identity: complete determinant argument

Let \(B_{J,n}\) be the determinant with first row all ones and remaining rows
\((d_{J+i+j})_{j=0}^n\), \(i=0,\ldots,n-1\). Let \(N_{J,n}\) replace that first row by \((L_{J+j})_{j=0}^n\). Successive column differences give

\[
B_{J,n}=(-1)^nK_{J,n}.
\]

Successive row differences in the original pencil give

\[
\det[X-L_{J+i+j}]_{0\le i,j\le n}
=(-1)^n(XB_{J,n}-N_{J,n}),
\]

so \(N_{J,n}=(-1)^nK_{J,n}\rho_{J,n}\).

Now take the \((n+2)\)-square matrix with rows

\[
(1)_{j=0}^{n+1},\quad
(L_{J+j})_{j=0}^{n+1},\quad
(d_{J+i+j})_{j=0}^{n+1}\quad(0\le i<n).
\]

Its determinant is \(D_{J,n+1}\): take successive column differences, expand at the first row, and undo the remaining successive row differences. Removing its first two rows and its first and last columns gives \(D_{J+1,n}\). Its four single-deletion minors are respectively \(N_{J+1,n},N_{J,n},B_{J+1,n},B_{J,n}\). Desnanot–Jacobi therefore gives

\[
D_{J,n+1}D_{J+1,n}
=N_{J+1,n}B_{J,n}-N_{J,n}B_{J+1,n}
=K_{J,n}K_{J+1,n}\delta_{J,n}.
\]

Thus, including \(n=0\),

\[
\boxed{\delta_{J,n}
=\frac{D_{J,n+1}D_{J+1,n}}{K_{J,n}K_{J+1,n}}.}
\tag{3.2}
\]

### Primitive integer content

Choose any positive integer \(M\) clearing \(L_J,\ldots,L_{J+2n+1}\). Put \(\ell_j=ML_j\), \(t_j=Md_j\), and

\[
U_{J,r}=\det[t_{J+i+j}]_{i,j<r},\qquad
V_{J,n}=\det[t_{J+i+j}-t_{J+i+j+1}]_{i,j<n}.
\]

Let \(\widetilde A=MA\), \(c=Mb\), and define

\[
P_{J,n}=\ell_JV_{J,n}+c^T\operatorname{adj}(\widetilde A)c,
\qquad g_{J,n}=\gcd(|P_{J,n}|,MV_{J,n}).
\]

For \(n=0\), use \(V=1\) and \(P=\ell_J\). Equation (3.1) gives

\[
\rho_{J,n}=\frac{P_{J,n}}{MV_{J,n}},\qquad
q_{J,n}=\frac{MV_{J,n}}{g_{J,n}}.
\]

Using \(D_{J,r}=U_{J,r}/M^r\) and \(K_{J,n}=V_{J,n}/M^n\) in (3.2),

\[
\delta_{J,n}=\frac{U_{J,n+1}U_{J+1,n}}{M V_{J,n}V_{J+1,n}}.
\]

The advanced determinant cancels exactly:

\[
\boxed{\gamma_{J,n}
=\frac{U_{J,n+1}U_{J+1,n}}{g_{J+1,n}V_{J,n}}.}
\tag{3.3}
\]

The finite test and the uniform conjecture are consequently

\[
\boxed{B U_{J,n+1}U_{J+1,n}<g_{J+1,n}V_{J,n},}
\qquad
\boxed{\forall k\ge1:\ \sup_{J,n}
\frac{g_{k,J+1,n}V_{k,J,n}}{U_{k,J,n+1}U_{k,J+1,n}}=+\infty.}
\tag{3.4}
\]

This is an exact primitive-content identification of CZO. Increasing the clearing multiple does not manufacture evidence: under \(M\mapsto aM\), \(U_{J,r}\mapsto a^rU_{J,r}\), \(V\mapsto a^nV\), and \(P,g\mapsto a^{n+1}P,a^{n+1}g\). Both sides of the finite inequality scale by \(a^{2n+1}\).

## 4. What the elementary degree obstruction extends to

Write \(c_k=2^{2k}/(2^{2k}-1)\), and keep \(k\) fixed. Exclude the finitely many primes dividing \(2(2^{2k}-1)\), and, harmlessly, primes at most \(s\). For any remaining prime satisfying

\[
(J+2n)/2<p\le J,
\]

the same elementary binomial argument as in the seventh-zeta note gives

\[
p^sL_N\equiv c_k/2\pmod p\quad(p\le N<2p),
\]

and

\[
p^{s-1}d_{p+a}\equiv\frac{c_k}{4}\frac{2^{-a}}{a+1}\pmod p
\quad(0\le a\le p-2).
\tag{4.1}
\]

The constants are units at the permitted primes. With \(t=J-p\), the scaled Schur matrix is the same universal matrix

\[
B_n(t)_{ij}=\frac1{t+i+j+1}-\frac1{2(t+i+j+2)},
\]

up to invertible diagonal factors and the unit \((c_k/4)2^{-t}\). Its exceptional primes are controlled by the same positive integer

\[
S_n(J)=\sum_{a=0}^n2^a\binom na\binom{J+n}{n-a}.
\]

If \(p\nmid S_n(J)\), the inverse scaled Schur matrix is integral at \(p\); the Schur correction has pole order at most \(s-1\), while \(L_J\) has exact pole order \(s\). Hence \(v_p(q_{J,n})=s\).

The published on-paper Jacobi determinant evaluation and entropy estimates apply unchanged, because \(B_n\) and \(S_n\) do not depend on \(k\). Along \(J\to\infty\), \(n=o(J)\), the elementary dyadic prime estimate therefore yields

\[
\liminf\frac{\log q_{J,n}}J\ge\frac{s}{3}\log2.
\tag{4.2}
\]

The companion analytic argument also applies for each fixed \(k\). The changes of variables \(x=e^{-t}\), \(y=(1-x)/2\) give the explicit positive density

\[
w_k(y)=\frac{c_k}{(2k)!}\,
\frac{[-\log(1-2y)]^{2k}}{1-y},\qquad 0<y<1/2.
\]

For fixed \(0<a<b<1/2\), put \(z=(2-a-b)/(b-a)>1\) and \(R=z+\sqrt{z^2-1}\). The same Legendre evaluation bound gives

\[
\frac{(b-a)w_k(a)\,a^J}{(n+1)^2R^{2n}}
\le e_{k,J,n}\le\zeta(2k+1)\,2^{-J}.
\]

Along \(n=o(J)\), the logarithmic corrections from the denominator on the left vanish after division by \(J\). Letting \(a\uparrow1/2\), then using \(e_{J,n}/2\le\delta_{J,n}<e_{J,n}\), gives

\[
\frac{\log\delta_{J,n}}J\longrightarrow-\log2.
\]

Consequently,

\[
\boxed{\liminf\frac{\log\gamma_{J,n}}J
\ge\left(\frac{s}{3}-1\right)\log2
=\frac{2(k-1)}3\log2.}
\tag{4.3}
\]

For every fixed \(k\ge2\), this is positive. No path with \(J\to\infty\) and \(n=o(J)\) can supply admission; its cost instead tends to infinity. Thus cofinal witnesses must have degree tending to infinity. There also exist \(c(k)>0,J_0(k)\) such that any successful test with \(J\ge J_0(k)\) has \(n\ge c(k)J\), by contradiction with a sequence of successful sublinear-degree pairs.

For \(k=1\), this particular elementary estimate gives only zero on the right of (4.3). It does **not** prove a positive exponential obstruction for \(\zeta(3)\). A stronger prime estimate or a separate argument would be needed. Constants in these arguments may depend on the fixed weight; no simultaneous asymptotic estimate for varying \(k=k(J)\) is asserted.

## 5. Gram capacity, integer residuals, and the missing converse

Let \(\mathcal K_{J,n}=1/e_{J,n}\), the actual inverse Gram mass. Then

\[
\gamma_{J,n}
=\frac{q_{J+1,n}}{\mathcal K_{J,n}}
\left(1-\frac{\mathcal K_{J,n}}{\mathcal K_{J+1,n}}\right),
\qquad 0<\frac{\mathcal K_{J,n}}{\mathcal K_{J+1,n}}\le\frac12.
\]

Therefore

\[
\frac{q_{J+1,n}}{2\mathcal K_{J,n}}
\le\gamma_{J,n}<\frac{q_{J+1,n}}{\mathcal K_{J,n}},
\qquad
\frac{\mathcal K_{J,n}}{q_{J+1,n}}<\gamma_{J,n}^{-1}
\le\frac{2\mathcal K_{J,n}}{q_{J+1,n}}.
\tag{5.1}
\]

CZO is exactly unbounded **previous inverse Gram mass divided by the advanced reduced denominator**, separately for every weight. This gives a precise denominator-normalized target for any proposed spectral provider.

Writing \(\rho_i=p_i/q_i\), the advanced integer residual satisfies

\[
0<q_1\zeta(s)-p_1=q_1e_1\le\gamma.
\tag{5.2}
\]

Thus CZO supplies arbitrarily small positive integer linear forms. It additionally controls the rational certificate envelope \(q_1(e_0-e_1)\). Dropping this envelope loses information.

### Explicit failure of the generic converse

Let

\[
\alpha=\sum_{j=0}^{\infty}2^{-2^j},\qquad
r_J=\sum_{j=0}^{J}2^{-2^j}.
\]

The reduced denominator of \(r_J\) is exactly \(q_J=2^{2^J}\), since its numerator after clearing is odd. The error is positive. If \(a=2^{-2^{J+1}}\le1/4\), then

\[
e_{J+1}=a^2+a^4+a^8+\cdots
\le\frac{a^2}{1-a}<a=r_{J+1}-r_J,
\]

so \(e_{J+1}<e_J/2\). Moreover \(q_Je_J\to0\): the same geometric majorant gives \(q_Je_J\le q_J^{-1}/(1-q_J^{-2})\). This proves \(\alpha\) irrational by the integer-separation argument. Nevertheless,

\[
q_{J+1}(r_{J+1}-r_J)=1
\]

for every \(J\). The adjacent admission fails already at budget 1. The example can be made a two-index family by ignoring the degree index.

This disproves the generic inference “irrationality plus positive errors and half contraction implies adjacent admission.” It does not disprove a converse for the special canonical Euler–Hankel family; that converse remains unproved and would need additional arithmetic information.

A useful sufficient reverse bridge would be a subsequence of canonical pairs with \(q_1/q_0\le C\) and \(q_0e_0\to0\). Then \(\gamma\le(q_1/q_0)q_0e_0\to0\). Another sufficient bridge is a uniform lower contraction bound \(e_1\ge\kappa e_0>0\) on a subsequence having \(q_1e_1\to0\). Neither bound is supplied by the existing half-contraction theorem.

## 6. Exact attachment to the existing Frontdoor integer-form endpoint

`IrrationalityOperator.Intermediate.SmallIntegerForms x` requires, for every \(\varepsilon>0\), integers \(p,q\) with

\[
0<qx-p<\varepsilon.
\]

`NumberTheory.Frontdoor.QuadraticWitness x` requires integer sequences with positive residual at most \(2/(t+3)^2\). CZO constructs such a witness using the **actual advanced canonical roots**: at stage \(t\), take a certificate at budget \(B=(t+3)^2\), then take \(p_t,q_t\) to be the numerator and denominator of that advanced root. Equation (5.2) gives the stronger bound

\[
0<q_t\zeta(s)-p_t<1/(t+3)^2\le2/(t+3)^2.
\]

This gives a direct new adapter into `NumberTheory.Frontdoor.irrational_of_quadraticWitness`, which already delegates to `IrrationalityOperator.Intermediate.E01_integer_form_soundness`. No identification of a zeta value with a Frontdoor digit series is required for this receiver attachment.

On paper, unrestricted `QuadraticWitness x` and `SmallIntegerForms x` are themselves equivalent to irrationality: finite pigeonhole approximation gives nonzero integer forms of arbitrarily small absolute value, and flipping both integer signs makes them positive; choosing one form at each quadratic threshold gives the sequence. These reverse directions forget canonical root provenance and hence do not reverse the CZO adapter.

### Why Frontdoor denominator nesting supplies no reverse admission

`NumberTheory.Frontdoor.denom_step` proves nesting for its chosen clearing denominators \(Q_t\), and its prefix recurrence gives

\[
R_{t+1}-R_t=c_t/Q_{t+1},\qquad
Q_{t+1}(R_{t+1}-R_t)=c_t\ge1.
\]

These are not necessarily the reduced denominators. If \(h_{t+1}=\gcd(P_{t+1},Q_{t+1})\), the reduced adjacent cost is \(c_t/h_{t+1}\). Admission would require a new cofinal cancellation estimate, not merely the existing nested-denominator or positive-tail theorem. If the reduced denominators themselves nest, Section 2 rules admission out outright.

Frontdoor's arithmetic certificates also concern its own `value b c`, localized to \((1/(b+1),1/b)\) for \(b\ge2\). The odd zeta values exceed 1. A claim of actual family membership would therefore need an explicit transformed readout and a membership proof; it is not part of the generic integer-form attachment.

## 7. Concrete bridge priorities

1. Formalize the all-weight Schur, Desnanot–Jacobi, and primitive-content identities (3.1)–(3.4) for the frozen roots. These expose the exact arithmetic target rather than a loose denominator estimate.
2. Add the reduced cross-numerator gcd lemma and exact finite capacity (2.2)–(2.4). They give inexpensive necessary conditions for candidate certificates and rule out nested reduced denominators.
3. Specialize the existing score and slope equivalences using `canonicalStructuralProviders`, so callers no longer supply structural hypotheses for the actual family.
4. Add an adapter from canonical adjacent certificates to `QuadraticWitness` or `SmallIntegerForms`. Preserve the explicit chosen numerator/denominator sequences in the proof.
5. Keep research effort focused on the cofinal ratio \(g_{J+1,n}V_{J,n}/(U_{J,n+1}U_{J+1,n})\). Positivity alone proves all terms have the right sign; it does not make that ratio unbounded.

## 8. Source map and exact names

All repository links below use the fixed source pin stated above. They are source references, not claims about execution or certification status.

- [ConjectureZetaOdd.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/ConjectureZetaOdd.lean): `AttackOnZeta.CONJECTURE_ZETA_ODD`; `ConjectureZetaOdd.CONJECTURE_ZETA_ODD_IFF_EXPLICIT_ADJACENT_CHECKS`.
- [UniformAdjacentSaturation.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentSaturation.lean): `crossNumerator_cast_identity`, `adjacentCheck_iff_crossCheck`, `ADJACENT_ADMISSION_IFF_SCORE_SATURATION`.
- [UniformAdjacentAdmission.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentAdmission.lean): `ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION`; `irrational_of_adjacent_admission`.
- [OddZetaUniformStructuralClosure.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaUniformStructuralClosure.lean): `canonicalStructuralProviders`; `AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL`.
- [ConjectureZetaOddCertificates.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/ConjectureZetaOddCertificates.lean): `CONJECTURE_ZETA_ODD_IFF_DIAGONAL_CERTIFICATES`; `batch_excludes_bounded_denominators`.
- [Seventh-zeta degree-escape arithmetic](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md): Sections 2–8 contain the predecessor Schur, prime-pole, Jacobi, entropy, and primitive-minor derivations generalized here.
- [Seventh-zeta degree-escape analysis](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md): the compact-interval polynomial lower bound used in the fixed-weight extension.
- [Intermediate/Core.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Irrationality-operator/Intermediate/Core.lean): `IrrationalityOperator.Intermediate.SmallIntegerForms`.
- [Intermediate/Edge01.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Irrationality-operator/Intermediate/Edge01.lean): `IrrationalityOperator.Intermediate.E01_integer_form_soundness`.
- [Frontdoor/IntegerWitness.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Irrationality-operator/Frontdoor/IntegerWitness.lean): `NumberTheory.Frontdoor.QuadraticWitness`; `irrational_of_quadraticWitness`.
- [Frontdoor/DenominatorEdge.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Irrationality-operator/Frontdoor/DenominatorEdge.lean): `NumberTheory.Frontdoor.denom_step`.
- [Frontdoor/NativeArithmetic.lean](https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Irrationality-operator/Frontdoor/NativeArithmetic.lean): `quadraticWitness_of_variable_tail`; `irrational_of_variable_tail`; `arithmeticCertificate_of_variable_tail`. These construct witnesses for that source's own series, not for the canonical odd-zeta roots.
