# FRONTDOOR_SPECIALISATION_1 — WX obligation register

Status: B-Tier research inputs; none is currently discharged by the uploaded spectral paper or the parent FRONTDOOR theorem.

The single target is FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE. The obligations below are deliberately separated so that no arithmetic, analytic, or geometric conclusion is inferred from an unrelated endpoint.

## WX01 — WX_PADIC_RESIDUE_MAP

[Endpoint folder](WX_PADIC_RESIDUE_MAP/README.md). [Prepared Lean input](WX_PADIC_RESIDUE_MAP/Input_uncompiled.lean).

Construct, for each admissible prime \(p\) and truncation \(K\), an exact rational linear map

\[
\mathfrak r_{p,K}:\mathbb Q[x]_{\le K}\to E_{p,K}
\]

whose coordinates are the selected leading p-adic principal-part coefficients of the multi-pole Beukers functional.

Required output:

- the explicit pole/residue basis;
- the exact target \(E_{p,K}\);
- the matrix entries and their p-adic valuations;
- a proof that the kernel is a rational subspace compatible with the real polynomial coefficient space;
- a rank or codimension estimate.

The paper's local blocks are inputs for this derivation, not a definition of the full map.

## WX02 — WX_KREIN_PADIC_INTERSECTION

[Endpoint folder](WX_KREIN_PADIC_INTERSECTION/README.md). [B-Tier native-package index](WX_KREIN_PADIC_INTERSECTION/NATIVE_PACKAGE_INDEX.md). [Prepared Lean input](WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean). [Derived rank-nullity edge](WX_KREIN_PADIC_INTERSECTION/Derived_uncompiled.lean).

Define

\[
C_{p,K}=\ker\mathfrak r_{p,K},
\qquad
W_{p,K}=V_K^+\cap C_{p,K}.
\]

Prove an explicit lower bound

\[
\dim W_{p,K}\ge \kappa_p K
\]

for some \(\kappa_p>0\) and all sufficiently large admissible \(K\). Preserve the coefficient-height bounds required by the determinant and spectral estimates.

The positive cone \(V_K^+\) must be the actual subspace from the source theorem, not an unspecified positive cone.

## WX03 — WX_FIXED_PRIME_SCALING (derived from WX02)

[Endpoint folder](WX_FIXED_PRIME_SCALING/README.md). [Prepared Lean bridge](WX_FIXED_PRIME_SCALING/Derived_uncompiled.lean). [B-Tier native package index](WX_FIXED_PRIME_SCALING/B_TIER_NATIVE_INDEX.md).

The WX02 interface already contains, for every fixed prime \(p\), a positive constant \(\kappa_p\) and a threshold \(h_0(p)\) such that

\[
\forall h\ge h_0(p):\quad
7\kappa_p h\le\dim W_{p,7h}.
\]

Set \(h_p(n)=h_0(p)+n+2\) and \(K_p(n)=7h_p(n)\). Then \(K_p(n)\to\infty\) and \(\dim W_{p,K_p(n)}\to\infty\). The folder's four Lean fields are therefore a formal consequence of the WX02 rank-lower field and standard atTop filter lemmas.

WX03 is not a separate arithmetic/source theorem once the stated WX02 rank bound is inhabited. The actual unresolved source obligation is the WX02 construction of that rank bound for the literal positive-Krein/residue-kernel intersection, including coefficient-height control.

**Admissibility caveat:** the current WX02 interface quantifies over every sufficiently large \(h\). If the source only gives a cofinal admissible subsequence, that selector must be represented explicitly in the WX02/WX03 interfaces. The prepared bridge does not erase this source-matching requirement.

Evidence: Derived_uncompiled.lean is prepared and included in the opt-in Lake glob, but remains uncompiled and not native-verified.

## WX04 — WX_PRIME_LOCAL_SPECTRAL_LIMIT

[Endpoint folder](WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md). [Prepared Lean input](WX_PRIME_LOCAL_SPECTRAL_LIMIT/Input_uncompiled.lean). [B-Tier native-package index](WX_PRIME_LOCAL_SPECTRAL_LIMIT/NATIVE_PACKAGE_INDEX.md). [Effective-rank normalization reduction](WX_PRIME_LOCAL_SPECTRAL_LIMIT/EFFECTIVE_RANK_NORMALIZATION.md). [Prepared finite-moment bridge](WX_PRIME_LOCAL_SPECTRAL_LIMIT/Normalization_uncompiled.lean).

For each fixed prime \(p\), use the WX03 cofinal truncation \(r_p(n)\), with source degree \(K_{p,n}=7r_p(n)\), and let \(d_{p,n}=\dim W_{p,K_{p,n}}\). Restrict the actual Beukers pencil to \(W_{p,K_{p,n}}\), form

\[
M_{p,n}=X_{p,n}X_{p,n}^{T},\qquad
G_{p,n}=X_{p,n}T_{K_{p,n}}X_{p,n}^{T},
\qquad
D_{p,n}=M_{p,n}^{-1/2}G_{p,n}M_{p,n}^{-1/2}.
\]

The original unscaled compactification collapses to \(\delta_1\). The new B-Tier normalization candidate is

\[
a_{p,n}=\frac{d_{p,n}}{\operatorname{tr}(D_{p,n})},
\qquad
t_{p,n,i}=\frac1{1+a_{p,n}\lambda_{p,n,i}},
\]

where \(\lambda_{p,n,i}>0\) are the generalized eigenvalues of \((G_{p,n},M_{p,n})\).

The exact new source-side obligation is the fixed-prime effective-rank estimate

\[
\boxed{
\exists\rho_p>0,\ n_p,\quad
\forall n\ge n_p:\quad
\frac{\operatorname{tr}(D_{p,n})^2}
     {\operatorname{tr}(D_{p,n}^2)}
\ge \rho_p d_{p,n}.
}
\tag{ER_p}
\]

The already derived uniform Frobenius bound \(\operatorname{tr}(D_{p,n}^2)\le C_0^2\) shows that the sufficient trace lower bound

\[
\operatorname{tr}(D_{p,n})\ge c_p\sqrt{d_{p,n}}
\]

implies \((ER_p)\). Under \((ER_p)\), the trace-normalized eigenvalue empirical measures have mean one and uniformly bounded second moment. Markov and Paley–Zygmund then give both a uniform upper-tail bound and a positive amount of mass away from zero. After compactification, every weak subsequential limit has no atom at zero and is not \(\delta_1\).

The remaining WX04 tasks are:

1. derive \(M_{p,n}\succ0\) from the WX02 basis independence;
2. obtain \(G_{p,n}\succ0\) from a valid strict Krein-positivity theorem for the actual WX02 intersection — this is still upstream open;
3. prove \((ER_p)\), or the sufficient trace lower bound, for the actual p-adic residue/Krein intersection;
4. derive the finite spectral readout from the native matrix CFC and symmetric spectral theorem;
5. construct empirical probabilities on the compact subtype \(Icc\ 0\ 1\) and use native Prokhorov compactness for a weak subsequence;
6. derive no-zero-atom by the normalized tail bound and Portmanteau;
7. derive local uniform Stieltjes convergence from weak convergence and the compact-set Lipschitz bound, using the native resolvent-transform package for integrability/analyticity.

The uploaded paper's Theorem 6.10(2) controls \(\det(CC^T)\) under an integer polynomial-height hypothesis; it does not prove \((ER_p)\) or the trace lower bound. WX02's current rational height budget does not yet imply that integer-height hypothesis. The uniform Frobenius bound alone also does not imply effective rank, as the positive-definite counterexample in EFFECTIVE_RANK_NORMALIZATION.md shows.

Compactness supplies subsequential existence only. It does not supply uniqueness or prime separation. WX05 must still prove linear independence of the centered covariance measures for the actual resulting family \((\nu_p)\); nontriviality of each individual limit is necessary but not sufficient.
 
## WX05 — WX_PRIME_COVARIANCE_MOMENT_RANK

[Endpoint folder](WX_PRIME_COVARIANCE_MOMENT_RANK/README.md). [Prepared Lean input](WX_PRIME_COVARIANCE_MOMENT_RANK/Input_uncompiled.lean).

This is the principal arithmetic-to-algebraic bridge.

For a finite tuple \(p_1,\ldots,p_d\), rational \(z_0>1\), and a FRONTDOOR code with all but a selected finite block of digits frozen, define the block map

\[
\Phi_J(u_1,\ldots,u_d)=
\bigl(\mathscr R_{p_1,c(u)}(z_0),\ldots,
\mathscr R_{p_d,c(u)}(z_0)\bigr).
\]

For every lower cutoff \(n\), prove that one can choose a fixed block \(J=(j_1,\ldots,j_d)\), with every \(j_\ell\ge n\), such that for product-almost every assignment of the other digits the rational map \(\Phi_J\) has nonzero Jacobian at some point of its real digit box.

The Jacobian entries are exactly

\[
\frac{1}{C_{p_i,c}}
\int t^{j_\ell+1}
\left(\frac1{z_0-t}-\mathscr R_{p_i,c}(z_0)\right)d\nu_{p_i}(t).
\]

A useful intermediate measure condition for WX05-M is: for almost every full code, the centered signed covariance measures

\[
d\sigma_{p_i,c,z_0}(t)=
\frac{1}{C_{p_i,c}}
\left(\frac1{z_0-t}-\mathscr R_{p_i,c}(z_0)\right)d\nu_{p_i}(t)
\]

are linearly independent as signed measures and have no atom at zero. The Hausdorff moment uniqueness argument then gives spanning of every late moment tail for that full code. Finite-dimensional selection produces a code-dependent block \(J(c,n)\) with nonzero determinant at the code's own digit values.

This does not establish the fixed-block RankBlock contract. The selected block may depend on its own digits, so conditioning on its complement is not justified. WX05 is therefore split into three obligations:

- **WX05-M:** prime covariance-measure independence and pointwise-code moment-tail spanning;
- **WX05-L:** a measurable leave-one-block-out selector determined by the complementary digits;
- **WX05-U:** one fixed late block for almost every complement, or a finite-cover alternative with the conditional product-measure estimate needed by WX06.

The exact native package index and proof design are in [B_TIER_NATIVE_INDEX.md](WX_PRIME_COVARIANCE_MOMENT_RANK/B_TIER_NATIVE_INDEX.md) and [PROOF_DESIGN.md](WX_PRIME_COVARIANCE_MOMENT_RANK/PROOF_DESIGN.md). The pointwise finite-dimensional selection source is [MomentTailSelection_uncompiled.lean](WX_PRIME_COVARIANCE_MOMENT_RANK/MomentTailSelection_uncompiled.lean). It is registered but uncompiled.

## WX06 — WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE

[Endpoint folder](WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE/README.md). [Prepared Lean input](WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE/Input_uncompiled.lean).

Prove the exact finite-block lemma:

- nonzero Jacobian at one point implies algebraic dominance of the rational block map;
- composition with every nonzero rational polynomial remains a nonzero rational function;
- after clearing denominators, the numerator is a nonzero polynomial of total degree at most \(d\deg Q\);
- Schwartz–Zippel bounds the fraction of digit-block assignments satisfying the relation by
  \[
  \frac{d\deg Q}{\min_{\ell}M_{j_\ell}(s)}.
  \]

This is a proof obligation with an elementary algebraic proof once WX05 is available.

## WX07 — WX_FUNCTION_SPECIALISATION

[Endpoint folder](WX_FUNCTION_SPECIALISATION/README.md). [Prepared Lean input](WX_FUNCTION_SPECIALISATION/Input_uncompiled.lean).

Prove the rational evaluation reduction: every nonzero polynomial over \(\mathbb Q(z)\) has a rational specialization \(z_0>1\) at which it remains a nonzero polynomial over \(\mathbb Q\), avoiding all coefficient poles. This turns scalar generic algebraic independence at rational \(z_0\) into algebraic independence of analytic functions over \(\mathbb Q(z)\).

## WX08 — WX_FRONTDOOR_HAUSDORFF_TRANSFER

[Endpoint folder](WX_FRONTDOOR_HAUSDORFF_TRANSFER/README.md). [Prepared Lean input](WX_FRONTDOOR_HAUSDORFF_TRANSFER/Input_uncompiled.lean).

Use the already proved FRONTDOOR scale relation

\[
N_nD_n^s\to L_{b,s}\in(0,\infty)
\]

to show that every uniform-product-null set of codes has \(\mathcal H^s\)-null image. This is a new transfer lemma for the specialization, but it uses only the exact parent cylinder estimates.

## WX09 — WX_AX_PRIME_FAMILY_IDENTIFICATION

[Endpoint folder](WX_AX_PRIME_FAMILY_IDENTIFICATION/README.md). [Prepared Lean input](WX_AX_PRIME_FAMILY_IDENTIFICATION/Input_uncompiled.lean).

Optional AX transport, required only if the spectral construction is claimed to be an instance of the registered HVR/AHVR/AHVRPNT endpoints:

- identify the actual prime-indexed restricted Beukers pencils with the relevant operator/spectral data;
- identify their measures with the HVR measure contracts;
- identify the prime-indexed arithmetic statistics with the principal AHVRPNT reconstruction;
- prove all family quantifiers and local identifications explicitly.

The existing principal AX endpoints are abstract single-carrier contracts. They do not automatically supply a prime-indexed family of measures.

## Dependency order

\[
\text{WX01}\to\text{WX02}\to\text{WX03}\to\text{WX04}
\to\text{WX05}\to\text{WX06}\to\text{WX07},
\]

with WX08 completing the Hausdorff conclusion. WX09 is an optional identification route, not a substitute for WX01–WX05.

The prepared Lean interface retains the same Beukers pencil but exposes a positive scale \(a_{p,K}\) as open construction data. For generalized eigenvalues \(\lambda_{p,K,i}=\beta_{p,K,i}^{-1}>0\), its compactified nodes are
\[
t_{p,K,i}=\frac{1}{1+a_{p,K}\lambda_{p,K,i}}
=\frac{\beta_{p,K,i}}{\beta_{p,K,i}+a_{p,K}}.
\]
The case \(a_{p,K}=1\) is the original obstructed normalization. The existence of a scale and subsequence producing a prime-sensitive family satisfying WX05 is not established.

The main theorem consumes WX01, WX02, and WX04–WX08 as one dependent record; WX03 is derived internally from the WX02 rank-lower field by the prepared fixed-prime bridge. The optional WX09 AX-identification extension uses the very same measure family. The residue-source identification and concrete determinant/statistic readouts still have to be established. Every Lean module is explicitly uncompiled.

No obligation is marked proved merely because its interface has been named.
