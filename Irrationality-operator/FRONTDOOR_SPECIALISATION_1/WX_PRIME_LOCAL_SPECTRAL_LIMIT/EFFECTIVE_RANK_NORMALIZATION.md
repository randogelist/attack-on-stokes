# WX04 — Effective-rank normalization bridge

**Classification:** B-Tier derivation and precise open criterion.  
**Endpoint:** WX_PRIME_LOCAL_SPECTRAL_LIMIT.  
**Status:** the implication below is derived on paper; the effective-rank hypothesis is open.

## 1. The existing normalization really collapses

Let \(r_{p,n}\) be the fixed-prime truncation parameter from WX03, so the polynomial degree is \(K_{p,n}=7r_{p,n}\). Put

\[
d_{p,n}=\dim W_{p,7r_{p,n}},
\]

and abbreviate the two \(d_{p,n}\times d_{p,n}\) Gram matrices by \(M=M_{p,n}\) and \(G=G_{p,n}\). Assuming the two positive-definiteness hypotheses, set

\[
D=M^{-1/2}GM^{-1/2}\succ0
\]

and let \(\lambda_1,\ldots,\lambda_d>0\) be its eigenvalues, where \(d=d_{p,n}\).

The source matrix \(T_K\) in the monomial coefficient basis has

\[
(T_K)_{mm}=\zeta(7)-H_m^{(7)}
=\sum_{r>m}r^{-7}
\]

and, for \(n>m\),

\[
|(T_K)_{mn}|
=\frac{H_n^{(6)}-H_m^{(6)}}{6(n-m)}
\le\frac{\sum_{r>m}r^{-6}}{6(n-m)}.
\]

Consequently,

\[
\sup_K\|T_K\|_F^2
\le
\sum_{m\ge0}\left(\sum_{r>m}r^{-7}\right)^2
+\frac{2\zeta(2)}{36}
\sum_{m\ge0}\left(\sum_{r>m}r^{-6}\right)^2
=:C_0^2<\infty.
\]

If \(Y=M^{-1/2}X\), then \(YY^T=I_d\) and \(D=YT_KY^T\), so

\[
\operatorname{tr}(D^2)=\|D\|_F^2\le C_0^2.
\tag{1}
\]

For scale \(a=1\), the compactified nodes are \(t_i=(1+\lambda_i)^{-1}\). Therefore

\[
\frac1d\sum_i|1-t_i|
\le\frac1d\sum_i\lambda_i
\le\frac{C_0}{\sqrt d},
\]

and the empirical measures converge to \(\delta_1\) whenever \(d\to\infty\). This rules out the original unscaled realization.

## 2. Canonical trace normalization

The generalized eigenvalues are basis-invariant. A canonical scale is therefore

\[
\boxed{
a_{p,n}=\frac{d_{p,n}}{\operatorname{tr}(D_{p,n})}.
}
\tag{2}
\]

It is positive because \(D_{p,n}\succ0\). Put

\[
x_i=a_{p,n}\lambda_i,\qquad
\mu_{p,n}=\frac1d\sum_{i=1}^{d}\delta_{x_i}.
\]

Then the first moment is exactly normalized:

\[
\int x\,d\mu_{p,n}(x)
=\frac{a_{p,n}}d\sum_i\lambda_i=1.
\tag{3}
\]

The compactified spectral measure is the pushforward under

\[
\phi(x)=\frac1{1+x}:
\qquad
\nu_{p,n}=\phi_*\mu_{p,n}
=\frac1d\sum_i\delta_{1/(1+a_{p,n}\lambda_i)}.
\]

The trace normalization alone is **not** enough. The missing quantitative condition is effective rank.

## 3. The exact effective-rank hypothesis

Define

\[
\operatorname{erank}(D)
=\frac{\operatorname{tr}(D)^2}{\operatorname{tr}(D^2)}.
\]

The proposed WX04 source-side estimate is

\[
\boxed{
\exists\rho_p>0,\ n_p,\quad
\forall n\ge n_p:\quad
\operatorname{erank}(D_{p,n})\ge\rho_p d_{p,n}.
}
\tag{ER\(_p\)}
\]

It says that the positive spectral mass is spread across a linear proportion of the available eigen-directions, rather than concentrated in \(o(d)\) exceptional eigenvalues.

By (2),

\[
\int x^2\,d\mu_{p,n}(x)
=\frac{a_{p,n}^2}{d}\operatorname{tr}(D_{p,n}^2)
=\frac{d}{\operatorname{erank}(D_{p,n})}
\le\frac1{\rho_p}.
\tag{4}
\]

Thus the normalized eigenvalue measures have a uniform second-moment bound.

## 4. Consequences: tightness and interior mass

Equation (3) and Markov's inequality give

\[
\mu_{p,n}((R,\infty))\le\frac1R.
\tag{5}
\]

Hence the upper tails of the normalized eigenvalues are uniformly tight.

For a lower-tail/non-collapse bound, use the elementary Paley–Zygmund estimate. If \(X\ge0\), \(\mathbb E X=1\), and \(\mathbb E X^2\le1/\rho_p\), then

\[
\mathbb P(X\ge\tfrac12)
\ge
\frac{(1-\tfrac12)^2(\mathbb E X)^2}{\mathbb E X^2}
\ge\frac{\rho_p}{4}.
\]

Applying this to \(\mu_{p,n}\) gives

\[
\boxed{
\nu_{p,n}([0,\tfrac23])\ge\frac{\rho_p}{4}.
}
\tag{6}
\]

Indeed, \(x\ge1/2\) implies \(\phi(x)\le2/3\).

For every \(0<\delta<1\), (5) also gives

\[
\boxed{
\nu_{p,n}([0,\delta))
=\mu_{p,n}((\delta^{-1}-1,\infty))
\le\frac{\delta}{1-\delta}.
}
\tag{7}
\]

Equations (6) and (7) are the two exact estimates needed for WX04:

- (7) prevents limiting mass from accumulating at zero;
- (6) prevents the limit from being \(\delta_1\).

## 5. Weak subsequential limit and no-zero-atom conclusion

Each \(\nu_{p,n}\) is a probability measure supported on \([0,1]\). The pinned native package provides compactness of the probability-measure space on a compact space. Thus, for each fixed \(p\), a subsequence has a weak limit \(\nu_p\).

For \(U_\delta=[0,\delta)\), which is open in the relative topology of \([0,1]\), Portmanteau gives

\[
\nu_p(U_\delta)
\le\liminf_j\nu_{p,n_j}(U_\delta)
\le\frac{\delta}{1-\delta}.
\]

Since \(\{0\}\subset U_\delta\) for every \(\delta>0\),

\[
\boxed{\nu_p(\{0\})=0.}
\]

For the closed set \(F=[0,2/3]\), the closed-set Portmanteau inequality and (6) give

\[
\nu_p(F)
\ge\limsup_j\nu_{p,n_j}(F)
\ge\frac{\rho_p}{4}.
\]

Consequently,

\[
\boxed{\nu_p\ne\delta_1.}
\]

This proves that **if** \((ER_p)\) holds, the trace-normalized compactified spectral measures have a weakly convergent subsequence with no atom at zero and with a definite amount of mass away from \(1\).

The compactness and Portmanteau steps are native-library bridges. The effective-rank estimate is the new mathematical burden.

## 6. Why the current Frobenius bound does not imply effective rank

A positive-definite counterexample is

\[
D_d=\operatorname{diag}(1,d^{-2},\ldots,d^{-2}).
\]

It satisfies

\[
\operatorname{tr}(D_d^2)
=1+(d-1)d^{-4}\le2,
\]

so it obeys the same type of uniform Frobenius bound as (1). But

\[
\operatorname{erank}(D_d)
=\frac{(1+(d-1)d^{-2})^2}
       {1+(d-1)d^{-4}}
\longrightarrow1,
\]

not a positive multiple of \(d\).

Under the trace normalization, \(a_d=d/\operatorname{tr}(D_d)\sim d\). One compactified node tends to zero and the other \(d-1\) nodes tend to one, so the empirical measures still converge to \(\delta_1\).

Therefore neither positive definiteness nor the uniform Frobenius bound proves \((ER_p)\). The new estimate must use the actual arithmetic/Krein intersection.

## 7. Exact source-side theorem still required

By (1), a sufficient form of \((ER_p)\) is a trace lower bound

\[
\boxed{
\operatorname{tr}(D_{p,n})\ge c_p\sqrt{d_{p,n}}
}
\tag{TL\(_p\)}
\]

for some \(c_p>0\) and all sufficiently large fixed-prime truncations. Indeed,

\[
\operatorname{erank}(D_{p,n})
=\frac{\operatorname{tr}(D_{p,n})^2}
       {\operatorname{tr}(D_{p,n}^2)}
\ge\frac{c_p^2}{C_0^2}d_{p,n}.
\]

Since

\[
\operatorname{tr}(D_{p,n})
=\operatorname{tr}(M_{p,n}^{-1}G_{p,n}),
\]

the remaining source theorem is a lower bound for the positive trace of the relative Beukers pencil on the actual p-adic residue/Krein intersection.

This is the proposed new endpoint:

**WX04-E1 — fixed-prime positive trace / effective-rank lower bound.**

The uploaded paper's Theorem 6.10(2) does not prove it: that theorem bounds \(\det(CC^T)\) for integer coefficient matrices of polynomially bounded height. It does not bound \(\operatorname{tr}(M^{-1}G)\), and WX02's rational numerator/denominator budget does not yet imply its polynomial integer-height hypothesis.

## 8. Basis-free projection identity: the exact source-side quantity

The trace lower bound has a basis-free form. Let \(X\) be any full-row-rank coefficient matrix whose rows span the actual intersection \(W_{p,K}\), and put

\[
M=XX^T,\qquad Y=M^{-1/2}X,\qquad P=Y^TY=X^TM^{-1}X.
\]

Then \(YY^T=I_d\), and \(P\) is the orthogonal projection in the monomial coefficient space onto \(W_{p,K}\). For the symmetric Beukers matrix \(T_K\),

\[
D=YT_KY^T.
\]

Cyclicity of trace gives the exact identities

\[
\boxed{
\operatorname{tr}(D)=\operatorname{tr}(P T_K),
\qquad
\operatorname{tr}(D^2)=\|P T_K P\|_F^2.
}
\]

Consequently,

\[
\boxed{
\operatorname{erank}(D)
=
\frac{\operatorname{tr}(P T_K)^2}
     {\|P T_K P\|_F^2}.
}
\]

This removes basis-coordinate artifacts from the remaining obligation. The sufficient WX04-E1 statement is exactly

\[
\boxed{
\operatorname{tr}(P_{p,K}T_K)
\ge c_p\sqrt{\dim W_{p,K}}
}
\]

along the WX03 fixed-prime sequence.

The denominator is already controlled by the uniform Frobenius bound on \(T_K\). Thus the open problem is a lower bound for the positive trace of the Beukers operator compressed to the literal p-adic residue/Krein intersection.

The source Krein decomposition explains why this trace should be interpreted as total positive moment energy on an admissible positive subspace. Turning that interpretation into the displayed quantitative lower bound requires the actual WX02 annihilation/positivity theorem; it is not supplied by the name of the subspace or by its dimension alone.

This is the most direct interface between WX02 and WX04:

\[
\text{p-adic residue kernel}
\cap
\text{positive Krein subspace}
\quad\Longrightarrow\quad
\text{lower bound on }\operatorname{tr}(P_{p,K}T_K).
\]

## 9. Stieltjes local-uniform convergence after weak convergence

Once \(\nu_{p,n_j}\Rightarrow\nu_p\), the kernel

\[
k_z(t)=\frac1{z-t}
\]

is bounded and continuous in \(t\in[0,1]\) for every \(z\notin[0,1]\). Weak convergence therefore gives pointwise convergence of the Stieltjes transforms.

For a compact \(S\subset\mathbb C\setminus[0,1]\), put

\[
\delta_S=\operatorname{dist}(S,[0,1])>0.
\]

For \(z,w\in S\) and \(t\in[0,1]\),

\[
\left|\frac1{z-t}-\frac1{w-t}\right|
\le\frac{|z-w|}{\delta_S^2}.
\]

All probability-measure Stieltjes transforms therefore have the same Lipschitz constant on \(S\). A finite-net argument upgrades pointwise convergence to uniform convergence on \(S\).

The native resolvent-transform package also supplies analyticity of each limiting transform away from its support. The locally_uniform field should be derived from weak convergence and the compact-set Lipschitz estimate, not left as an independent research input.

## 10. Next proof batch

1. Derive slope_pos from WX02 basis independence.
2. Keep gram_pos blocked until the WX02 strict Krein-positivity audit is resolved.
3. Define \(D=M^{-1/2}GM^{-1/2}\) using the pinned matrix CFC/spectral packages.
4. Derive its eigenvalue and characteristic readout.
5. Prove WX04-E1 in basis-free form, preferably through a prime-sensitive lower bound for \(\operatorname{tr}(P_{p,K}T_K)\).
6. Set \(a=d/\operatorname{tr}(D)\) and derive (3)–(7).
7. Construct empirical probability measures on the compact subtype Icc 0 1, take a subsequence, and derive no_zero_atom.
8. Derive local uniform Stieltjes convergence and then the FRONTDOOR deformation regularity fields.

**Evidence boundary:** the trace-normalization implication is a B-Tier derivation. WX04-E1, WX02 strict positivity, and the actual prime-indexed measure family remain open. No Lean compilation, native work pass, final certification, database admission, or publication is claimed.
