# WX_PRIME_COVARIANCE_MOMENT_RANK

**Spine endpoint:** WX05  
**Batch:** Prime-local spectral construction  
**Status:** OPEN — B-Tier; native package index and proof design prepared; current upstream normalization gives zero rank; not Lean-verified.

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

A useful intermediate measure condition for WX05-M is: for almost every full code, the centered signed covariance measures

\[
d\sigma_{p_i,c,z_0}(t)=
\frac{1}{C_{p_i,c}}
\left(\frac1{z_0-t}-\mathscr R_{p_i,c}(z_0)\right)d\nu_{p_i}(t)
\]

are linearly independent and have no atom at zero. The Hausdorff moment uniqueness argument then gives spanning of every late moment tail for that full code. Finite-dimensional selection produces a block \(J(c,n)\) with nonzero determinant at the code's own digit values. This is weaker than the fixed-block RankBlock contract.

The required independence must be derived from the prime-local construction. It is not supplied by positivity alone. Even if it holds for almost every full code, the moment-tail argument may select a block using the very digits in that block. WX05 therefore also needs a leave-one-block-out selection argument, followed by fixed-block uniformization (or a proved finite-cover alternative) before the uniform Fubini/Schwartz–Zippel bound can be applied.

## B-Tier indexed package map

- [B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md) indexes the reusable FRONTDOOR, measure-theoretic, polynomial-density, signed-measure, resolvent, and finite-dimensional native packages.
- [PROOF_DESIGN.md](PROOF_DESIGN.md) gives the covariance-measure formulation, pointwise moment-tail proof, exact quantifier gap, and a possible finite-cover route.
- The upstream WX01–WX03 package map remains in [WX03's native index](../WX_FIXED_PRIME_SCALING/B_TIER_NATIVE_INDEX.md).

A pure finite-dimensional Lean bridge is prepared in [MomentTailSelection_uncompiled.lean](MomentTailSelection_uncompiled.lean). Given the tail-spanning proposition, it selects d distinct late indices whose moment vectors are linearly independent; a second lemma turns independent moment columns into a nonzero matrix determinant. These lemmas do not prove the measure-theoretic tail-spanning premise, leave-one-block-out selection, or fixed-block uniformization.

The design splits the work into three noninterchangeable obligations:

1. **WX05-M — pointwise moment-tail rank:** prime covariance-measure independence plus no atom at zero gives spanning of every late moment tail; finite-dimensional algebra then selects a block for each full code.
2. **WX05-L — leave-one-block-out selection:** prove that a late block can be selected measurably from its complementary coordinates, without using the selected block's own digits.
3. **WX05-U — fixed-block uniformization:** obtain one block independently of the complementary code, or prove the finite-cover alternative with the conditional product-measure estimate needed by WX06.

WX05-M does not imply WX05-L or WX05-U. The existing Input_uncompiled.lean contract is preserved.

## Dependency contract

- Inputs: WX_PRIME_LOCAL_SPECTRAL_LIMIT; certified FRONTDOOR digit bounds.
- Downstream: WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Start with the exact derivative identity and the signed covariance measure. Prove the pointwise-complement moment-tail lemma using the native moment-determinacy packages. Keep the fixed-block uniformization as a separate open theorem. A nondegenerate prime-dependent measure family is essential.

## Upstream obstruction

The [WX04 spectral-collapse diagnostic](../WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md#static-mathematical-obstruction-collapse-of-the-present-spectral-normalization) shows that the currently proposed unscaled measures all converge to the same point mass. Their centered covariance measures vanish. A revised prime-sensitive spectral readout must precede any positive Jacobian-rank claim. This does not refute the abstract WX05 criterion, but obstructs its present instantiation.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no native proof verification or compilation. The new index and design are static B-Tier artifacts. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
