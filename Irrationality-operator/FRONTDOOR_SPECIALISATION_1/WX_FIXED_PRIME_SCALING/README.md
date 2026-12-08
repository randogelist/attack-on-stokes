# WX_FIXED_PRIME_SCALING

**Spine endpoint:** WX03  
**Batch:** Prime-local spectral construction  
**Status:** OPEN — B-Tier research obligation; not Lean-verified.

**Native package index:** [B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md). This indexes reusable packages and records the WX02 ⇒ WX03 derived route.

## Exact obligation

Construct a growing sequence of admissible truncations \(K\to\infty\) for each fixed prime \(p\in\mathcal P_0\), with

\[
\dim W_{p,K}\to\infty.
\]

This is a separate obligation. The cited outer-range local theorem has \(K/2<p\le K\), and the explicit determinant theorem uses \(K=2p-1\). Neither statement alone gives a fixed-\(p\), \(K\to\infty\) family.

The inner-range multi-pole results may help, but their exact hypotheses must be checked before using them for fixed \(p\).

## Dependency contract

- Inputs: WX_PADIC_RESIDUE_MAP; WX_KREIN_PADIC_INTERSECTION.
- Downstream: WX_PRIME_LOCAL_SPECTRAL_LIMIT
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Keep p fixed and let K grow; provide a single explicitly specified family. The outer-prime bounds K/2 < p ≤ K and K=2p-1 cannot be replayed as fixed-prime limits.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no proof or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
