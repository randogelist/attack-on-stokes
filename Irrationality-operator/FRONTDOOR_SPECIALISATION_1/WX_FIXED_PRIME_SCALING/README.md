# WX_FIXED_PRIME_SCALING

**Spine endpoint:** WX03  
**Batch:** Prime-local spectral construction  
**Status:** DERIVED CONDITIONAL BRIDGE PREPARED — uncompiled; not an independent source-level arithmetic obligation.

## Exact obligation

The interface asks, for each fixed prime \(p\in\mathcal P_0\), for truncations \(K_p(n)\to\infty\) such that

\[
\dim W_{p,K_p(n)}\to\infty.
\]

The WX02 interface already supplies

\[
\kappa_p>0,\qquad
\exists h_0(p)\ \forall h\ge h_0(p):
\quad
7\kappa_p h\le\dim W_{p,7h}.
\]

Choose

\[
h_p(n)=h_0(p)+n+2,\qquad K_p(n)=7h_p(n).
\]

Then \(K_p(n)\to\infty\) and

\[
\dim W_{p,K_p(n)}
\ge 7\kappa_p h_p(n)
\longrightarrow\infty.
\]

Thus WX03 follows from the quantitative rank estimate already required by WX02. No second prime-distribution theorem is needed, and no uniformity of \(h_0(p)\) or \(\kappa_p\) across primes is required.

## Prepared bridge

[Derived_uncompiled.lean](Derived_uncompiled.lean) constructs the WX03 record from WX02 using the explicit truncation above. It introduces no research axiom and is not compiled or native-verified.

[B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md) records the indexed package reuse plan and the exact native dependency roles.

## Interface caveat

The current WX02 Lean interface states the lower bound for every sufficiently large \(h\). If the source construction only provides a cofinal *admissible* subsequence, WX02 must encode that admissibility and a cofinal selector explicitly. Do not silently strengthen a sparse source result to all \(h\).

## Dependency contract

- Inputs: WX_PADIC_RESIDUE_MAP and WX_KREIN_PADIC_INTERSECTION.
- Derived endpoint: WX_FIXED_PRIME_SCALING.
- Downstream: WX_PRIME_LOCAL_SPECTRAL_LIMIT.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## Evidence boundary

The implication WX02 ⇒ WX03 is prepared as Lean source but remains uncompiled. The substantive source-side obligation is still the WX02 rank estimate for the actual positive/residue-kernel intersection. No proof, compilation, or A-Tier status is claimed for that estimate.
