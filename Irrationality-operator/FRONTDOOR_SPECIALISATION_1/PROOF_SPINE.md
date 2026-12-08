# FRONTDOOR_SPECIALISATION_1 — B-Tier proof spine

**Target:** FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE  
**Branch:** main  
**Status:** B-Tier derivation; conditional Lean receiver prepared in the parent Irrationality-operator package; not Lean-compiled; prime-local spectral construction remains open.

## 0. Exact target

Let \(b\ge2\), \(0<s<1\), and let \(H_{b,s}\) be the already established FRONTDOOR set. The target is to construct a fixed infinite set of primes \(\mathcal P_0\) (initial intended range: all primes \(p\ge11\)), prime-local probability measures \((\nu_p)_{p\in\mathcal P_0}\) on \([0,1]\), and a set \(G_{b,s}\subseteq H_{b,s}\) such that

\[
\mathcal H^s(H_{b,s}\setminus G_{b,s})=0
\]

and, for every \(x\in G_{b,s}\), the family of analytic functions

\[
\{\mathscr R_{p,\omega(x)}(z):p\in\mathcal P_0\}
\]

is algebraically independent over \(\mathbb Q(z)\).

Here \(\omega(x)\) is the unique FRONTDOOR digit code of \(x\). Algebraic independence means that for every finite tuple of distinct primes \(p_1,\ldots,p_d\) and every nonzero
\(P\in\mathbb Q(z)[X_1,\ldots,X_d]\),

\[
P\bigl(\mathscr R_{p_1,\omega(x)}(z),\ldots,
\mathscr R_{p_d,\omega(x)}(z)\bigr)\not\equiv0.
\]

This is a theorem about functions. It does not assert algebraic independence of their values at every complex point, and it does not assert irrationality or transcendence of any individual odd zeta value.

## 1. Reuse the exact FRONTDOOR code space

Use the Lean indexing in Frontdoor/Definitions.lean:

\[
q_j=\operatorname{denom}(b,j)=b^{3^{j+1}}+1,\qquad
r_j=\operatorname{ratio}(b,j),\qquad
M_j(s)=\operatorname{alphabet}(b,s,j).
\]

The code space is

\[
\Omega_{b,s}=\prod_{j\ge0}\{1,\ldots,M_j(s)\}.
\]

For \(c=(c_0,c_1,\ldots)\in\Omega_{b,s}\), its value is

\[
\pi_{b,s}(c)=
\frac{\operatorname{seed}(b)}{q_0}
+\sum_{j\ge0}\frac{c_j}{q_{j+1}}.
\]

The parent theorem NumberTheory.Frontdoor.frontdoor_native supplies compactness, perfectness, unique coding, irrationality, exact dimension \(s\), and positive finite critical measure for \(0<s<1\). Its exact proof spine is ../FRONTDOOR_SPINE.md.

Write

\[
N_n=\prod_{j<n}M_j(s),\qquad
D_n=\frac{2}{w_n(s)q_n}.
\]

The FRONTDOOR scale calculation gives a constant \(L_{b,s}\in(0,\infty)\) with

\[
N_nD_n^s\longrightarrow L_{b,s}.
\tag{FD-scale}
\]

A level-\(n\) prefix cylinder has uniform product probability \(N_n^{-1}\), and its image under \(\pi_{b,s}\) has diameter at most \(D_n\).

## 2. FRONTDOOR deformation

For \(c\in\Omega_{b,s}\), put

\[
a_j(c)=\frac{c_j}{q_{j+1}},\qquad
A_c(t)=1+\sum_{j\ge0}a_j(c)t^{j+1}.
\]

The exact alphabet bound gives

\[
0<a_j(c)\le\frac{1}{w_j(s)q_j}
\le\frac{1}{(j+3)^2q_j}.
\]

Thus the series converges uniformly on \([0,1]\), is positive there, and in fact has infinite radius of convergence. In particular,

\[
1\le A_c(t)\le
1+\sum_{j\ge0}\frac{1}{(j+3)^2q_j}
\qquad(0\le t\le1),
\]

uniformly in \(c\).

Once the measures \(\nu_p\) have been constructed, define

\[
C_{p,c}=\int_0^1 A_c(t)\,d\nu_p(t)>0,
\qquad
d\nu_{p,c}(t)=\frac{A_c(t)}{C_{p,c}}\,d\nu_p(t),
\]

and

\[
\boxed{
\mathscr R_{p,c}(z)=
\int_0^1\frac{d\nu_{p,c}(t)}{z-t},
\qquad z\in\mathbb C\setminus[0,1].
}
\]

The deformation uses the same FRONTDOOR code for every prime. The prime dependence is carried by \(\nu_p\), not by an arbitrary relabelling of one common measure.

## 3. Prime-local spectral construction from the Beukers/Krein source

The uploaded paper Zetahyperbolic (3) (1) (1).pdf supplies the following source-grounded ingredients:

1. The two-variable Beukers measure \(\Omega_7\) and its rational off-diagonal moment formula (Theorem 5.1).
2. The two-variable weight-seven pencil and its infinite-rank Krein decomposition (Theorem 5.2).
3. The explicit positive polynomial subspace \(V_K^+\) of Theorem 6.3(2). With \(K=7h\), it lies in
   \[
   W_K=\{x^{2h}(1-x)^hQ(x):\deg Q<4h\},
   \]
   has dimension at least \(h\), and its nonzero elements give strictly positive Beukers Gram forms at \(\zeta(7)\).
4. The positive derivative matrix \(M=C C^T\) for linearly independent basis polynomials.
5. The p-adic local pole blocks and determinant nonvanishing results of Theorems 6.1, 5.7, 6.3(1), and the multi-pole extensions of Theorem 6.9.
6. The zero quadratic growth of \(\log\det(C_KC_K^T)\) for polynomially bounded integer coefficient matrices in Theorem 6.10(2).

The paper's final discussion explicitly proposes combining p-adic residue-annihilating polynomial subspaces with the positive Krein cone as a route toward algebraic independence. It labels this as a future direction, not a theorem.

### 3.1 New p-adic subspace

For each prime \(p\in\mathcal P_0\) and truncation \(K\), construct an explicit rational residue map

\[
\mathfrak r_{p,K}: \mathbb Q[x]_{\le K}\longrightarrow E_{p,K},
\]

where \(E_{p,K}\) records the designated leading p-adic principal-part coefficients of the relevant multi-pole Beukers functional.

Define

\[
C_{p,K}=\ker\mathfrak r_{p,K},
\qquad
W_{p,K}=V_K^+\cap C_{p,K}.
\]

The residue map and its exact target are new construction data; they are not silently identified with a theorem already proved in the paper.

The first dimension gate is

\[
\dim W_{p,7h}\ge 7\kappa_p h
\tag{rank}
\]

for some \(\kappa_p>0\) and all sufficiently large admissible \(h\). It must be obtained by an explicit rank/codimension calculation for \(\mathfrak r_{p,7h}\) and the known lower bound on \(\dim V_{7h}^+\).

Once this WX02 estimate is proved for every sufficiently large admissible \(h\), WX03 is automatic: choose \(h_p(n)=h_0(p)+n+2\) and \(K_p(n)=7h_p(n)\). The prepared Derived_uncompiled.lean file formalizes this implication. Thus the fixed-prime source difficulty belongs to the WX02 rank construction, not to a second independent WX03 arithmetic theorem.

### 3.2 Restricted positive pencils

Choose a basis \(A_{p,K,0},\ldots,A_{p,K,h_{p,K}-1}\) of \(W_{p,K}\), and let \(X_{p,K}\) be its coefficient matrix. Restrict the two-variable Beukers pencil to this basis:

\[
G_{p,K}(Z)=G^{(7)}_{A_{p,K}}(Z),
\qquad
M_{p,K}=[Z]G_{p,K}(Z).
\]

Because \(W_{p,K}\subseteq V_K^+\), the evaluation matrix at \(Z=\zeta(7)\) is positive definite. Because the basis is linearly independent,

\[
M_{p,K}=X_{p,K}X_{p,K}^{T}\succ0.
\]

Set

\[
B_{p,K}=
G_{p,K}(\zeta(7))^{-1/2}
M_{p,K}
G_{p,K}(\zeta(7))^{-1/2}\succ0.
\]

Let \(\beta_{p,K,1},\ldots,\beta_{p,K,h_{p,K}}>0\) be its eigenvalues.

The original compactification \(\beta/(1+\beta)\) collapses under growing dimension; see [WX04](WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md). The conditional receiver therefore uses an explicit, still-open positive rescaling:

\[
t_{p,K,j}=\frac{\beta_{p,K,j}}{\beta_{p,K,j}+a_{p,K}}
=\frac1{1+a_{p,K}\lambda_{p,K,j}}\in(0,1),
\qquad \lambda_{p,K,j}=\beta_{p,K,j}^{-1},\quad a_{p,K}>0.
\]

No choice of \(a_{p,K}\) is claimed to supply prime separation.

Define the empirical probability measure

\[
\nu_{p,K}=\frac1{h_{p,K}}\sum_{j=1}^{h_{p,K}}\delta_{t_{p,K,j}}.
\]

The desired \(\nu_p\) is a weak limit along a fixed, coherently selected subsequence. Compactness of probability measures on \([0,1]\) gives subsequential existence once the dimension gate holds. It does not give uniqueness, a canonical subsequence, or prime separation.

## 4. Exact digit-variation formula

Fix a rational \(z_0>1\), and write \(g_{z_0}(t)=(z_0-t)^{-1}\). If a selected digit coefficient \(a_j=c_j/q_{j+1}\) is treated as a real variable, then

\[
\mathscr R_{p,c}(z_0)=
\frac{\int A_c(t)g_{z_0}(t)\,d\nu_p(t)}
{\int A_c(t)\,d\nu_p(t)}
\]

is a ratio of affine functions of that variable.

Differentiation gives

\[
\boxed{
\frac{\partial\mathscr R_{p,c}(z_0)}{\partial a_j}
=
\frac{1}{C_{p,c}}
\int_0^1 t^{j+1}
\bigl(g_{z_0}(t)-\mathscr R_{p,c}(z_0)\bigr)
\,d\nu_p(t).
}
\tag{variation}
\]

For a finite prime tuple \(p_1,\ldots,p_d\) and a block of distinct digit positions \(J=(j_1,\ldots,j_d)\), the Jacobian is

\[
\mathcal J_{i\ell}(c,z_0;J)=
\frac{1}{C_{p_i,c}}
\int_0^1 t^{j_\ell+1}
\bigl(g_{z_0}(t)-\mathscr R_{p_i,c}(z_0)\bigr)
\,d\nu_{p_i}(t).
\tag{Jacobian}
\]

This formula is the exact bridge from prime-local moment data to FRONTDOOR digit transversality. For each lower cutoff \(n\), fix the block \(J_n\) before sampling the complementary digits. A sufficient source-side condition is that, for almost every assignment of those complementary digits, there is a point of the \(J_n\)-block real box at which the \(d\) centered signed covariance measures
\[
d\sigma_{p_i,c,z_0}(t)=
\frac{1}{C_{p_i,c}}
\left(g_{z_0}(t)-\mathscr R_{p_i,c}(z_0)\right)d\nu_{p_i}(t)
\]
are linearly independent and have no atom at zero. For a fixed complement, this implies that the moment vectors span \(\mathbb R^d\) in every tail: otherwise a nonzero linear combination would have all sufficiently high moments zero, so multiplication by a power of \(t\) would give the zero measure by Hausdorff moment determinacy, forcing the combination to be supported at \(\{0\}\), a contradiction. This gives a late block for each complement. Uniformizing that choice to one predetermined block \(J_n\) which works for almost every complement is an additional part of WX05; it is not automatic from pointwise linear independence.

## 5. Finite-block algebraic dominance

Freeze every digit outside a block \(J=(j_1,\ldots,j_d)\), and let \(u_\ell\) denote the real variable replacing \(a_{j_\ell}\). For each prime \(p_i\), both numerator and denominator of \(\mathscr R_{p_i,c}(z_0)\) are affine functions of \(u_1,\ldots,u_d\). Hence

\[
\Phi_J(u)=
\bigl(\mathscr R_{p_1,c(u)}(z_0),\ldots,
\mathscr R_{p_d,c(u)}(z_0)\bigr)
\]

is a rational map from a real \(d\)-box to \(\mathbb R^d\).

If its Jacobian determinant is nonzero at one point of the box, then \(\Phi_J\) is dominant in characteristic zero. Therefore, for every nonzero
\(Q\in\mathbb Q[X_1,\ldots,X_d]\),

\[
Q(\Phi_J(u))
\]

is a nonzero rational function. Clearing the positive affine denominators gives a nonzero polynomial in the \(u_\ell\), of total degree at most \(d\deg Q\).

On the finite digit grid

\[
u_\ell\in
\left\{\frac{1}{q_{j_\ell+1}},\ldots,
\frac{M_{j_\ell}(s)}{q_{j_\ell+1}}\right\},
\]

the multivariate Schwartz–Zippel bound gives

\[
\mathbb P\bigl(Q(\Phi_J)=0\mid\text{digits outside }J\bigr)
\le
\frac{d\deg Q}{\min_\ell M_{j_\ell}(s)}.
\tag{SZ}
\]

The bound is useful because \(M_j(s)\to\infty\) for every fixed \(0<s<1\). Indeed, for interior \(s\), the FRONTDOOR clipping is eventually inactive, \(w_j(s)\asymp q_j^{\theta_s}\) with \(\theta_s=2(1-s)/(1+2s)<2\), and \(r_j\asymp q_j^2\). Hence \(M_j(s)\asymp q_j^{2-\theta_s}\to\infty\).

## 6. Generic scalar independence implies function independence

Suppose the finite-block rank condition is available for every finite prime tuple and rational \(z_0>1\): for every \(n\), there is a fixed block \(J_n\) of \(d\) indices, all at least \(n\), such that for product-almost every assignment of the other digits the rational block map has nonzero Jacobian somewhere in its real digit box.

For such a frozen complement, the conditional zero probability is at most
\[
\frac{d\deg Q}{\min_{\ell}M_{j_\ell}(s)}
\le
\frac{d\deg Q}{\inf_{j\ge n}M_j(s)}.
\]
Fubini and \(\inf_{j\ge n}M_j(s)\to\infty\) therefore imply

\[
\mathbb P_{b,s}
\left(
Q\bigl(\mathscr R_{p_1,c}(z_0),\ldots,
\mathscr R_{p_d,c}(z_0)\bigr)=0
\right)=0
\]

for every nonzero \(Q\in\mathbb Q[X_1,\ldots,X_d]\).

Take the countable union over all finite prime tuples, all rational \(z_0>1\), and all nonzero rational polynomials. Its complement \(G^{\mathrm{code}}_{b,s}\) has full product probability.

Now suppose a nonzero \(P\in\mathbb Q(z)[X_1,\ldots,X_d]\) gave an analytic identity. There exists a rational \(z_0>1\), avoiding the finitely many coefficient poles and zeros needed for specialization, such that \(P(z_0,X)\) is a nonzero polynomial over \(\mathbb Q\). Evaluating the alleged identity at \(z_0\) contradicts the scalar algebraic independence already obtained.

Thus every code in \(G^{\mathrm{code}}_{b,s}\) gives algebraic independence of the corresponding functions over \(\mathbb Q(z)\).

## 7. Transfer product-null exceptional sets to critical Hausdorff-null sets

This transfer uses the actual FRONTDOOR scale, not an assumption that the uniform product measure equals Hausdorff measure.

Let \(E\subseteq\Omega_{b,s}\) be product-measure null. By regularity, cover \(E\) by an open set of arbitrarily small product measure and decompose that open set into disjoint prefix cylinders, refining them to levels at least \(n\).

Each level-\(m\) cylinder has product mass \(N_m^{-1}\) and image diameter at most \(D_m\). From (FD-scale), there is \(C_{b,s}<\infty\) such that

\[
D_m^s\le\frac{C_{b,s}}{N_m}
\]

for all sufficiently large \(m\). Therefore the sum of the \(s\)-powers of the image-cylinder diameters is bounded by \(C_{b,s}\) times the product mass of the open cover. Letting that mass tend to zero proves

\[
\mathcal H^s(\pi_{b,s}(E))=0.
\]

Consequently,

\[
\mathcal H^s\bigl(H_{b,s}\setminus
\pi_{b,s}(G^{\mathrm{code}}_{b,s})\bigr)=0.
\]

This completes the geometric part of the T3 implication.

## 8. Final assembly

The proof chain is

\[
\boxed{
\begin{array}{c}
\text{FRONTDOOR native code space and scale}\\
\Downarrow\\
\text{p-adic residue subspace }C_{p,K}\\
\cap\\
\text{positive Krein subspace }V_K^+\\
\Downarrow\\
\text{prime-local positive pencils }G_{p,K}\\
\Downarrow\\
\text{coherent limiting measures }\nu_p\\
\Downarrow\\
\text{prime covariance-moment Jacobian rank}\\
\Downarrow\\
\text{finite-block algebraic dominance}\\
\Downarrow\\
\text{Schwartz--Zippel + Fubini}\\
\Downarrow\\
\text{generic scalar algebraic independence}\\
\Downarrow\\
\text{algebraic independence over }\mathbb Q(z)\\
\Downarrow\\
\text{critical-Hausdorff-full FRONTDOOR specialization}.
\end{array}
}
\]

The exact final declaration is

\[
\boxed{\texttt{FRONTDOOR\_T3\_PRIME\_LOCAL\_RESOLVENT\_ALGEBRAIC\_INDEPENDENCE}.}
\]

## 9. Critical source limitation

The paper's local p-adic estimates are not yet a fixed-prime spectral family. In particular, Theorem 6.1(2)–(3) treats the outer range \(K/2<p\le K\), and Theorem 6.3(1) sets \(K=2p-1\). These are prime/truncation-scale statements; they do not themselves prove the fixed-prime rank lower bound required by WX02.

The source-level fixed-prime difficulty is the WX02 construction of \(V_{p,K}^{+}\cap C_{p,K}\) with dimension growing linearly in \(K\). WX03 is the formal sequence-selection consequence once that quantitative WX02 estimate is supplied; it is not an additional prime-distribution input. The limiting measure and persistence of p-adic separation in the limiting covariance moments remain separate WX04/WX05 obligations.

No part of the finite-block genericity argument may be used to conceal this missing arithmetic construction.
