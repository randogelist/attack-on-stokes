# WX_KREIN_PADIC_INTERSECTION

**Spine endpoint:** WX02  
**Batch:** Arithmetic geometry  
**Status:** OPEN — B-Tier research obligation; not Lean-verified.

## Exact obligation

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

## Dependency contract

- Inputs: WX_PADIC_RESIDUE_MAP; actual positive subspace V_K^+.
- Downstream: WX_FIXED_PRIME_SCALING; WX_PRIME_LOCAL_SPECTRAL_LIMIT
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## Native-package index and first proof task

See [NATIVE_PACKAGE_INDEX.md](NATIVE_PACKAGE_INDEX.md) for the B-Tier index of reusable native packages, source-theorem map, evidence boundaries, and exact rank-nullity derivation.

The first proof task is to prove the rank-nullity lower bound using the actual residue map and its restriction to V_K^+. Treat coefficient height and positivity as separate requirements. In particular, do not infer a linear-dimensional intersection until the eventual row-count bound for WX01 is available.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no proof or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
