# WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE

**Spine endpoint:** WX06  
**Batch:** FRONTDOOR independence closure  
**Status:** OPEN — B-Tier research obligation; not Lean-verified.

## Exact obligation

Prove the exact finite-block lemma:

- nonzero Jacobian at one point implies algebraic dominance of the rational block map;
- composition with every nonzero rational polynomial remains a nonzero rational function;
- after clearing denominators, the numerator is a nonzero polynomial of total degree at most \(d\deg Q\);
- Schwartz–Zippel bounds the fraction of digit-block assignments satisfying the relation by
  \[
  \frac{d\deg Q}{\min_{\ell}M_{j_\ell}(s)}.
  \]

This is a proof obligation with an elementary algebraic proof once WX05 is available.

## Dependency contract

- Inputs: WX_PRIME_COVARIANCE_MOMENT_RANK; finite digit boxes and conditional uniform product laws.
- Downstream: WX_FUNCTION_SPECIALISATION.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## B-Tier native-package index

See [B_TIER_INDEX.md](B_TIER_INDEX.md) for the indexed source map, exact native FRONTDOOR work-check receipts, pinned Mathlib polynomial/Schwartz–Zippel/inverse-function-theorem APIs, and the ordered B-Tier proof chain.

The index distinguishes already-native supporting packages from new WX06 bridges. In particular, it identifies the sharp Schwartz–Zippel supremum-over-monomials route needed to retain the current \(d\deg(Q)/m\) bound, and records the measurability, real/complex response, and product-measure steps that remain to be proved.

## Canonical numbered assembly

See [ASSEMBLY.md](ASSEMBLY.md) and [main-endpoints/Endpoint_uncompiled.lean](main-endpoints/Endpoint_uncompiled.lean).
The five numbered supplications are pulled together by the facade. Alphabet
growth, grid decay, the finite-grid bound and probability transfer have
prepared proof bodies. The exact remaining local inputs are
WX06BlockPolynomial and WX06BlockResampling; these are open propositions,
not declared axioms. The original Input_uncompiled.lean is unchanged.

## First proof task

Formalize the rational-map dominance argument, denominator clearing and the finite-grid Schwartz–Zippel bound. Keep the rank premise explicit.

## Evidence boundary

This folder reserves one endpoint of the existing spine; it declares no new axiom and claims no native proof verification or compilation. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
