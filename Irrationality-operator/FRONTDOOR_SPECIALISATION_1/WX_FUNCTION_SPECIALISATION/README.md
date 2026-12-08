# WX_FUNCTION_SPECIALISATION

**Spine endpoint:** WX07  
**Batch:** FRONTDOOR independence closure  
**Status:** OPEN — B-Tier research obligation; not Lean-verified.

## Exact obligation

Prove the rational evaluation reduction: every nonzero polynomial over \(\mathbb Q(z)\) has a rational specialization \(z_0>1\) at which it remains a nonzero polynomial over \(\mathbb Q\), avoiding all coefficient poles. This turns scalar generic algebraic independence at rational \(z_0\) into algebraic independence of analytic functions over \(\mathbb Q(z)\).

## Dependency contract

- Inputs: WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE; certified FRONTDOOR digit bounds.
- Downstream: WX_FRONTDOOR_HAUSDORFF_TRANSFER.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Derive the specialization argument for nonzero rational-coefficient polynomial relations, using countably many rational evaluation points and the fixed-block probability estimate.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no proof or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
