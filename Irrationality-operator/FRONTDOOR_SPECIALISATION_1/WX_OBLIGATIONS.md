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

[Endpoint folder](WX_KREIN_PADIC_INTERSECTION/README.md). [B-Tier native-package index](WX_KREIN_PADIC_INTERSECTION/NATIVE_PACKAGE_INDEX.md). [Prepared Lean input](WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean).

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

[Endpoint folder](WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md). [Prepared Lean input](WX_PRIME_LOCAL_SPECTRAL_LIMIT/Input_uncompiled.lean).

For each fixed \(p\), restrict the actual Beukers pencil to \(W_{p,K}\), form

\[
B_{p,K}=G_{p,K}(\zeta(7))^{-1/2}
M_{p,K}G_{p,K}(\zeta(7))^{-1/2},
\]

and compactify its positive eigenvalues by \(t=\beta/(1+\beta)\).

Prove:

1. \(G_{p,K}(\zeta(7))\succ0\) and \(M_{p,K}\succ0\);
2. the empirical measures on \([0,1]\) have a coherently selected weakly convergent subsequence;
3. the selected subsequence is fixed once and used in every later definition;
4. the limit \(\nu_p\) has no atom at zero;
5. the associated Stieltjes transforms converge locally uniformly off \([0,1]\).

Compactness supplies subsequential existence only. It does not supply uniqueness or prime separation.

The unscaled relative-pencil normalization in the displayed construction also has a spectral-collapse obstruction, recorded in the WX04 endpoint folder. Any replacement must establish a nondegenerate, prime-sensitive limit before WX05 can be instantiated.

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

A sufficient measure formulation is: for almost every frozen complement, there is a point in the selected real digit block box at which the centered signed covariance measures

\[
d\sigma_{p_i,c,z_0}(t)=
\frac{1}{C_{p_i,c}}
\left(\frac1{z_0-t}-\mathscr R_{p_i,c}(z_0)\right)d\nu_{p_i}(t),
\]

are linearly independent as signed measures, with no atom at zero. The Hausdorff moment uniqueness argument then gives full rank among arbitrarily late moment vectors.

The required independence must be derived from the prime-local construction. It is not supplied by positivity alone. The selected block must be fixed from the prime tuple, evaluation point, and lower cutoff before the complementary digits are sampled; this fixed-block quantifier is what permits the uniform Fubini/Schwartz–Zippel bound. Pointwise linear independence of covariance measures for each complement only supplies a complement-dependent late block. Uniformizing that choice to a single block valid for almost every complement is a separate part of WX05.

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

The main theorem consumes WX01, WX02, and WX04–WX08 as one dependent record; WX03 is derived internally from the WX02 rank-lower field by the prepared fixed-prime bridge. The optional all-nine-input theorem consumes WX09 on the very same measure family. The residue-source identification and concrete determinant/statistic readouts still have to be established. Every Lean module is explicitly uncompiled.

No obligation is marked proved merely because its interface has been named.
