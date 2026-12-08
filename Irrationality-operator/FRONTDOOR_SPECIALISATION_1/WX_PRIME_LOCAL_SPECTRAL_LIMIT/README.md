# WX_PRIME_LOCAL_SPECTRAL_LIMIT

**Spine endpoint:** WX04  
**Batch:** Prime-local spectral construction  
**Status:** OPEN — B-Tier; current normalization obstructed by the collapse derived below; not Lean-verified.

## Exact obligation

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

## Dependency contract

- Inputs: WX_KREIN_PADIC_INTERSECTION; WX_FIXED_PRIME_SCALING.
- Downstream: WX_PRIME_COVARIANCE_MOMENT_RANK.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## B-Tier work records

- [NATIVE_PACKAGE_INDEX.md](NATIVE_PACKAGE_INDEX.md) — pinned native packages, reusable declarations, exact WX04 field map, and upstream boundaries.
- [EFFECTIVE_RANK_NORMALIZATION.md](EFFECTIVE_RANK_NORMALIZATION.md) — trace-normalized spectral scale, effective-rank criterion, no-zero-atom proof, and the remaining trace lower bound.
- [Normalization_uncompiled.lean](Normalization_uncompiled.lean) — finite trace-scale and normalized first/second-moment identities; prepared and uncompiled.

## First proof task

Establish the exact spectral readout and determine the normalization necessary for a nondegenerate prime-local limit. The current compactification has the obstruction recorded below.

## Static mathematical obstruction: collapse of the present spectral normalization

This is a diagnostic of the current proposal, not a change to the parent target.

Let \(T_K\) denote the symmetric weight-seven Beukers matrix in the monomial coefficient basis, evaluated at \(Z=\zeta(7)\), as in the source moment formula. Its diagonal entries are
\[
(T_K)_{mm}=\zeta(7)-H_m^{(7)}.
\]
For \(n>m\), its off-diagonal entries satisfy
\[
|(T_K)_{mn}|=
\frac{H_n^{(6)}-H_m^{(6)}}{6(n-m)}
\le \frac{\sum_{r>m}r^{-6}}{6(n-m)}.
\]
Consequently the monomial matrices have a uniform Frobenius bound:
\[
\sup_K\|T_K\|_F^2
\le
\sum_{m\ge0}\left(\sum_{r>m}r^{-7}\right)^2
+\frac{2\zeta(2)}{36}
\sum_{m\ge0}\left(\sum_{r>m}r^{-6}\right)^2
<\infty.
\]

For any linearly independent coefficient rows \(X=X_{p,K}\) in the proposed positive subspace, write \(M=XX^T\), \(G=XT_KX^T\), and \(Y=M^{-1/2}X\), so that \(YY^T=I\). The positive matrix
\[
D=M^{-1/2}GM^{-1/2}=YT_KY^T
\]
has \(\|D\|_F\le C\), uniformly in \(p,K\). If its eigenvalues are \(\lambda_1,\ldots,\lambda_h>0\), the eigenvalues of \(B=G^{-1/2}MG^{-1/2}\) are their reciprocals, with multiplicity.

The present compactification therefore gives
\[
t_i=\frac{\beta_i}{1+\beta_i}=\frac1{1+\lambda_i}.
\]
It follows that
\[
\frac1h\sum_{i=1}^{h}|1-t_i|
\le\frac1h\sum_{i=1}^{h}\lambda_i
\le \frac{C}{\sqrt h}.
\]
In particular, under the growing-dimension premise of WX03,
\[
\nu_{p,K}\Rightarrow\delta_1
\]
for every fixed prime, independently of the choice of positive coefficient subspace. This conclusion requires the stated matrix readout and the positive-definiteness premise; it is a paper-level derivation, not a native Lean work pass.

The FRONTDOOR deformation of \(\delta_1\) leaves it equal to \(\delta_1\), hence every resulting response is \(1/(z-1)\). Thus the present unscaled spectral normalization cannot support WX05 or the algebraic-independence target. Mere absence of mass at zero does not prevent this collapse.

**Required repair:** preserve the prime-local arithmetic construction but investigate a nontrivial spectral normalization or a different prime-sensitive measure readout before asserting WX05. The exact frozen target remains unchanged; the original realization route is obstructed.

## Prepared conditional spectral interface

The prepared Lean interface retains the same Beukers pencil but exposes a positive scale \(a_{p,K}\) as open construction data. For generalized eigenvalues \(\lambda_{p,K,i}=\beta_{p,K,i}^{-1}>0\), its compactified nodes are
\[
t_{p,K,i}=\frac{1}{1+a_{p,K}\lambda_{p,K,i}}
=\frac{\beta_{p,K,i}}{\beta_{p,K,i}+a_{p,K}}.
\]
The case \(a_{p,K}=1\) is the original obstructed normalization. The existence of a scale and subsequence producing a prime-sensitive family satisfying WX05 is not established.

[Input_uncompiled.lean](Input_uncompiled.lean) ties the nodes to the exact characteristic polynomial of the restricted pencil and takes the scale, weak limit, and deformation regularity as explicit hypotheses. This is a conditional interface, not a proof of its satisfiability.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no native proof verification or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
