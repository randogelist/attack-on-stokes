# WX05 — B-Tier proof design

**Endpoint:** WX_PRIME_COVARIANCE_MOMENT_RANK  
**Input contract:** Input_uncompiled.lean (preserved)  
**Native package map:** B_TIER_NATIVE_INDEX.md  
**Status:** B-Tier derivation; pointwise moment-tail argument identified; fixed-block uniformization and prime separation remain open. No Lean compilation is claimed.

## 1. The exact differential identity

Fix a prime-local probability measure \(\nu_i\) on \([0,1]\), a frozen complementary digit assignment, and a real block parameter vector \(u\). Write

\[
A_u(t)=A_0(t)+\sum_{\ell=1}^{d}u_\ell t^{j_\ell+1},
\qquad
C_i(u)=\int A_u(t)\,d\nu_i(t),
\]

and, for \(x>1\),

\[
R_i(u;x)=
\frac{\int A_u(t)(x-t)^{-1}\,d\nu_i(t)}
{C_i(u)}.
\]

Since every admissible digit coefficient is nonnegative and \(A_u(t)\ge1\) on \([0,1]\), a probability measure gives \(C_i(u)\ge1\). Thus the denominator is strictly positive.

Differentiating the quotient in the block coordinate \(u_\ell\) gives

\[
\boxed{
\frac{\partial R_i}{\partial u_\ell}(u;x)
=
\frac1{C_i(u)}
\int t^{j_\ell+1}
\left((x-t)^{-1}-R_i(u;x)\right)d\nu_i(t).
}
\tag{1}
\]

This is exactly the entry already encoded by Core_uncompiled.lean's covarianceMatrix. The first Lean bridge should prove (1) from differentiation under the integral and the quotient rule, rather than introduce another research input.

## 2. Centered signed covariance measures

Define

\[
d\sigma_{i,u,x}(t)=
\frac1{C_i(u)}
\left((x-t)^{-1}-R_i(u;x)\right)d\nu_i(t).
\tag{2}
\]

For \(x>1\), the density is bounded and continuous on \([0,1]\). Therefore:

- \(\sigma_{i,u,x}\) is a finite signed measure;
- \(\sigma_{i,u,x}([0,1])=0\);
- if \(\nu_i(\{0\})=0\), then \(\sigma_{i,u,x}(\{0\})=0\).

The covariance matrix is the moment matrix

\[
M_{i\ell}(u;x,J)=
\int_0^1t^{j_\ell+1}\,d\sigma_{i,u,x}(t).
\tag{3}
\]

The desired nonzero Jacobian is therefore equivalent to linear independence of the selected moment vectors.

## 3. Pointwise-complement moment-tail theorem

The following is the first mathematical lemma to formalize.

**Moment-tail lemma.** Let \(d\ge1\), and let \(\sigma_1,\ldots,\sigma_d\) be finite real signed measures supported on \([0,1]\). Assume:

1. \(\sigma_1,\ldots,\sigma_d\) are linearly independent as signed measures;
2. \(\sigma_i(\{0\})=0\) for every \(i\).

For \(j\ge0\), define

\[
v_j=
\left(
\int t^{j+1}\,d\sigma_1(t),\ldots,
\int t^{j+1}\,d\sigma_d(t)
\right)\in\mathbb R^d.
\]

Then for every \(n\ge0\),

\[
\boxed{
\operatorname{span}_{\mathbb R}\{v_j:j\ge n\}=\mathbb R^d.
}
\tag{4}
\]

### Proof

Suppose the span in (4) were proper. Finite-dimensional linear algebra gives a nonzero vector \(a=(a_1,\ldots,a_d)\) annihilating every \(v_j\) with \(j\ge n\). Set

\[
\sigma=\sum_{i=1}^{d}a_i\sigma_i.
\]

Then

\[
\int t^{j+1}\,d\sigma(t)=0
\qquad(j\ge n).
\]

Weight by \(t^{n+1}\), obtaining the finite signed measure

\[
d\tau(t)=t^{n+1}\,d\sigma(t).
\]

For every \(k\ge0\),

\[
\int t^k\,d\tau(t)
=
\int t^{k+n+1}\,d\sigma(t)=0.
\]

Write the Jordan decomposition \(\tau=\tau^+-\tau^-\). The preceding identity says that \(\tau^+\) and \(\tau^-\) have equal integrals against every monomial, hence every polynomial. By Weierstrass approximation on \([0,1]\), they have equal integrals against every continuous function. Finite-measure uniqueness then gives \(\tau^+=\tau^-\), so \(\tau=0\).

Since \(t^{n+1}>0\) on \((0,1]\), \(\tau=0\) implies that \(\sigma\) vanishes on \((0,1]\). The no-atom condition gives \(\sigma(\{0\})=0\), hence \(\sigma=0\). This contradicts the assumed linear independence of the \(\sigma_i\), because \(a\ne0\). Therefore (4) holds.

### Native implementation route

Use the exact package chain in [B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md):

- Jordan decomposition for the signed combination;
- withDensity by \(t^{n+1}\);
- polynomial density on the compact interval;
- finite-measure uniqueness from continuous-function integrals;
- finite-dimensional basis selection.

This is a theorem about actual finite signed measures. It must not be replaced by an assumption that all moments are nonzero individually.

## 4. Finite-dimensional block selection

The pure finite-dimensional implication now has a prepared source module: [MomentTailSelection_uncompiled.lean](MomentTailSelection_uncompiled.lean). It takes the tail-spanning proposition as input, selects a distinct Fin d block with independent moment vectors, and proves that independent columns give a nonzero determinant. The module is registered in the opt-in Lake library but remains uncompiled.

For a fixed **full code** at which the covariance measures are linearly independent, apply (4) and choose \(d\) distinct indices

\[
j_1,\ldots,j_d\ge n
\]

such that \(v_{j_1},\ldots,v_{j_d}\) are linearly independent. The determinant of the matrix with these vectors as columns is nonzero. The real block point is the restriction of that same full code to the selected coordinates.

Thus the lemma gives a code-dependent block \(J=J(c,n)\) with a nonzero determinant at that code. It does **not** show that \(J\) is independent of its own digit coordinates, measurable with respect to the complement, or fixed across almost every complement.

## 5. The quantifier gap: fixed-block uniformization

The current WX05 contract requires

\[
\forall n\;\exists J\;\forall^{\text{a.e. complement}}c_{J^c}\;
\exists u\;\det M(c_{J^c},u;J)\ne0.
\tag{5}
\]

The moment-tail lemma gives only the code-dependent statement

\[
\forall n\;\forall^{\text{a.e. full code}}c\;
\exists J=J(c,n)\;\exists u=c|_J\;
\det M(c|_{J^c},u;J)\ne0.
\tag{6}
\]

The difference between (5) and (6) is substantive. The selected block can depend on its own digits. Conditioning on the complement is therefore not justified by (6), and countability of the set of possible blocks does not repair this dependence.

The work should be split into three separate obligations:

- **WX05-M:** prime covariance-measure independence and the pointwise moment-tail theorem;
- **WX05-L:** a measurable leave-one-block-out selector, where the chosen block is determined by the complementary coordinates and not by its own digits;
- **WX05-U:** uniformization to one fixed late block, or a finite-cover alternative with the conditional product-measure estimate needed by WX06.

Do not mark WX05 closed after proving WX05-M alone.

## 6. Finite-cover alternative for WX05-U

A possible sufficient replacement for (5) is a finite-cover block criterion. For each cutoff \(n\), find finitely many late blocks

\[
\mathcal J_n=\{J_1,\ldots,J_{m_n}\}
\]

and complement-measurable rank events \(E_{J_r}\), each saturated along its own block, such that:

1. the union of the events has complement measure at most \(\varepsilon_n\);
2. on \(E_{J_r}\), the corresponding block map has a nonzero Jacobian at some point of its real digit box;
3. the conditional product-measure estimate from WX06 gives a bad-relation bound \(\delta_n\) on each event;
4. \(\varepsilon_n+m_n\delta_n\to0\).

Then, by a union bound and the conditional estimate,

\[
\mathbb P(\text{bad relation})
\le \varepsilon_n+m_n\delta_n\longrightarrow0.
\]

This route is only a candidate. WX06 must prove the conditional estimate on each block-saturated event, and the growth of \(m_n\) must be controlled against the actual FRONTDOOR alphabet sizes. No such bound is currently claimed.

## 7. Upstream prime-separation obstruction

The current WX04 diagnostic proves that the unscaled compactification has

\[
\nu_{p,K}\Rightarrow\delta_1
\]

for every fixed prime. For \(\nu_p=\delta_1\), the deformation remains supported at \(1\), every response equals \((x-1)^{-1}\), and every centered covariance measure (2) is zero.

Thus the current unscaled WX04 family cannot satisfy WX05. This is not a failure of the moment-tail lemma; it is a failure of its prime-measure independence hypothesis.

A repaired WX04 must prove a noncollapsed prime-sensitive limit and then establish the actual linear independence of the centered covariance measures. A positive scale \(a_{p,K}\) is not sufficient merely by being positive.

## 8. Acceptance criteria for this folder

WX05 is ready for downstream WX06 only after all of the following are separately supported:

- [ ] The derivative identity (1) is proved from the actual response definition.
- [ ] The signed measures (2) are finite and have no atom at zero.
- [ ] Prime covariance-measure independence is derived from the prime-local construction.
- [ ] The moment-tail lemma (4) is proved using native measure packages.
- [ ] Finite-dimensional selection produces the determinant block.
- [ ] Fixed-block uniformization (5), or the finite-cover alternative with its conditional bound, is proved.
- [ ] The chosen block is fixed before complementary digits are sampled.
- [ ] The WX04 delta-one collapse has been repaired for the actual measure family.

No item is marked passed by this design document. The existing Input_uncompiled.lean contract is preserved.
