# WX_FIXED_PRIME_SCALING

**Spine endpoint:** WX03  
**Batch:** Prime-local spectral construction  
**Status:** DERIVED CONDITIONAL BRIDGE PREPARED — uncompiled; not an independent source-level arithmetic obligation.

## Exact obligation

The interface asks, for each fixed prime \(p\in\mathcal P_0\), for truncations \(K_p(n)\to\infty\) such that

\[
\dim W_{p,K_p(n)}\to\infty.
\]

The current WX02 derived module proves from its explicit source-dimension and residue-row-density inputs

\[
\kappa_p>0,\qquad
\exists h_0(p)\ \forall h\ge h_0(p):
\quad
7\kappa_p h\le\dim W_{p,7h}.
\]

The Lean/paper index convention is important: the WX03 record field \(\texttt{truncation}\ p\ n\) stores \(h_p(n)\), while the paper cutoff is \(K_p(n)=7h_p(n)\). The Lean accessor \(\texttt{W2.dimension}\ p\ h\) is the dimension of the paper space \(W_{p,7h}\), whose coefficient space has width \(7h+1\). WX04 consumes the \(h\)-index directly; \(K_p(n)\) must not be passed as the second argument to the Lean dimension accessor.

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

The canonical entrypoint is [main-endpoints/Endpoint_uncompiled.lean](main-endpoints/Endpoint_uncompiled.lean). It imports the numbered supporting modules and constructs the existing WX03 record from WX02. No new research axiom or change to the statement is introduced.

| Layer | Source | Exact outputs |
|---|---|---|
| Contract | [Input_uncompiled.lean](Input_uncompiled.lean) | WX_FIXED_PRIME_SCALING (type only; kept narrow for conditional receivers) |
| supplication_01 | [Truncation_uncompiled.lean](supplication_01/Truncation_uncompiled.lean) | fixedPrimeTruncation, fixedPrimeTruncation_pos, fixedPrimeTruncation_tendsto |
| supplication_02 | [RankLower_uncompiled.lean](supplication_02/RankLower_uncompiled.lean) | fixedPrimeRankLower_at_truncation, fixedPrimeRankLower, fixedPrimeDimension_pos |
| supplication_03 | [DimensionLimit_uncompiled.lean](supplication_03/DimensionLimit_uncompiled.lean) | fixedPrimeDimension_tendsto |
| supplication_04 | [ConstructedResidue_uncompiled.lean](supplication_04/ConstructedResidue_uncompiled.lean) | explicit concrete selector, dimension rank loss, positivity and divergence |
| main-endpoints | [Endpoint_uncompiled.lean](main-endpoints/Endpoint_uncompiled.lean) | wxFixedPrimeScaling_of_kreinRank, wxFixedPrimeScaling_rank_lower |

The main chain imports:

~~~lean
import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.«main-endpoints».Endpoint_uncompiled
~~~

The quantitative readout is for the identical record consumed by WX04, with the full source degree K = 7 * truncation p n. [WorkCheck_uncompiled.lean](WorkCheck_uncompiled.lean) is the isolated facade-only work check; its exact package/target is listed in [main-endpoints/README.md](main-endpoints/README.md).

The older [Derived_uncompiled.lean](Derived_uncompiled.lean) is retained solely as a compatibility import, not a second proof implementation. The direct conditional receiver continues to import the narrow WX03 contract without requiring these proof modules. All modules remain explicitly uncompiled.

The parent Lake library registers only the WX03 subtree via its recursive glob; Lean uses a quoted identifier for the literal hyphenated directory.

[B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md) records the indexed package reuse plan and the exact native dependency roles.

## Concrete residue route — supplication_04

[ConstructedResidue_uncompiled.lean](supplication_04/ConstructedResidue_uncompiled.lean) consumes the upstream WX02 theorem constructed_intersection_lower_bound for WX01.constructed P. For fixed p, use h = 2*p+n+2 and K=7*h. The actual dimension is at least h-p=p+n+2. In particular K <= 14*d. The bound also gives d/h >= 1-p/h, hence the lower asymptotic ratio is at least one, not an assertion of equality.

The facade exposes wxFixedPrimeScaling_of_constructedResidue and the three corresponding exact quantitative readouts. This is a separate constructor on the concrete WX01 map; it is not definitionally the same selector as the generic wxFixedPrimeScaling_of_kreinRank. The existing main chain keeps the generic selector unchanged. Switching its dependent WX04 input requires explicit selection of this new route throughout that chain. No positive Gram, spectral limit or prime separation conclusion follows from this dimension bound.

All source remains uncompiled. The new route assumes an inhabited WX02 record (in particular its source-dimension premise); it does not construct WX02.

## Interface caveat

The current WX02 derived rank_lower theorem states the lower bound for every sufficiently large \(h\). If the source construction only provides a cofinal *admissible* subsequence, WX02 must encode that admissibility and a cofinal selector explicitly. Do not silently strengthen a sparse source result to all \(h\).

## Dependency contract

- Inputs: WX_PADIC_RESIDUE_MAP and WX_KREIN_PADIC_INTERSECTION.
- Derived endpoint: WX_FIXED_PRIME_SCALING.
- Downstream: WX_PRIME_LOCAL_SPECTRAL_LIMIT.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## Evidence boundary

The implication WX02 ⇒ WX03 is prepared as Lean source but remains uncompiled. The rank estimate is now derived from WX02's explicit positive_dimension and rowCount_bound hypotheses; establishing those hypotheses for the actual source remains separate. No proof, compilation, or A-Tier status is claimed for that estimate.
