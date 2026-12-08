# WX_PRIME_COVARIANCE_MOMENT_RANK

**Spine endpoint:** WX05  
**Batch:** Prime-local spectral construction  
**Status:** OPEN — B-Tier; current upstream normalization gives zero rank; not Lean-verified.

## Exact obligation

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

are linearly independent and have no atom at zero. The Hausdorff moment uniqueness argument then gives full rank among arbitrarily late moment vectors for that complement.

The required independence must be derived from the prime-local construction. It is not supplied by positivity alone. The selected block must be fixed from the prime tuple, evaluation point, and lower cutoff before the complementary digits are sampled; this fixed-block quantifier is what permits the uniform Fubini/Schwartz–Zippel bound. Pointwise linear independence of covariance measures for each complement only supplies a complement-dependent late block. Uniformizing that choice to a single block valid for almost every complement is a separate part of WX05.

## Dependency contract

- Inputs: WX_PRIME_LOCAL_SPECTRAL_LIMIT; certified FRONTDOOR digit bounds.
- Downstream: WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Prove covariance-moment rank with fixed late blocks, preserving the quantifier over almost every frozen complement. A nondegenerate prime-dependent measure family is essential.

## Upstream obstruction

The [WX04 spectral-collapse diagnostic](../WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md#static-mathematical-obstruction-collapse-of-the-present-spectral-normalization) shows that the currently proposed unscaled measures all converge to the same point mass. Their centered covariance measures vanish. A revised prime-sensitive spectral readout must precede any positive Jacobian-rank claim. This does not refute the abstract WX05 criterion, but obstructs its present instantiation.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no native proof verification or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
