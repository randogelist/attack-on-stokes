# WX_PADIC_RESIDUE_MAP

**Spine endpoint:** WX01  
**Batch:** Arithmetic geometry  
**Status:** OPEN — B-Tier research obligation; not Lean-verified.

## Exact obligation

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

## Dependency contract

- Inputs: None; fixed source formulas for the Beukers/multi-pole functional.
- Downstream: WX_KREIN_PADIC_INTERSECTION
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Derive the exact residue operator on a specified rational polynomial space. Distinguish rational linear equalities from congruence conditions on a lattice; a congruence kernel is not automatically a Q-linear subspace.

## B-Tier native package index

The dependency and source map is recorded in [B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md). It distinguishes verified native library APIs from source-level research inputs and leaves the source-to-matrix construction explicitly open.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no proof or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
