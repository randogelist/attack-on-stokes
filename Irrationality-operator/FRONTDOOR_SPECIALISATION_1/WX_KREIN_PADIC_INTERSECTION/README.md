# WX_KREIN_PADIC_INTERSECTION

**Spine endpoint:** WX02  
**Batch:** Arithmetic geometry  
**Status:** OPEN — B-Tier derivation prepared; not Lean-verified.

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

The source constraint space is the actual rational polynomial space from Theorem 6.3(2), represented by `PositiveKreinRow` in Core_uncompiled.lean. That predicate records the polynomial shape and negative-moment annihilation; it does not itself encode a positivity proof. Strict positivity of the actual Beukers Gram form is therefore a separate field.

## Current implementation

### Input_uncompiled.lean

- Defines `kreinConstraintSubspace` as the literal rational submodule of coefficient vectors satisfying the source polynomial-shape and first-h negative-Krein-moment constraints.
- Defines `residueLinearMap` from the exact WX01 rational residue matrix.
- Defines the exact kernel and the intersection submodule.
- Defines the intersection dimension as its actual `Module.finrank`.
- Refactors the endpoint record so it no longer assumes an unexplained `rank_lower` field.
- Keeps the source dimension, source Gram positivity, residue-row density, basis spanning, independence, and coefficient-height obligations explicit and separate.

### Derived_uncompiled.lean

The new generic theorem `finrank_intersection_ker_lower_bound` proves by native finite-dimensional rank-nullity that

\[
\dim(V\cap\ker R)\ge \dim V-\operatorname{rowCount}(R).
\]

Applied to the actual WX02 submodule, this gives

\[
\boxed{\dim W_{p,7h}\ge h-\operatorname{rowCount}(\mathfrak r_{p,h}).}
\]

The endpoint now derives the required linear bound from the two explicit quantitative inputs

\[
\dim V_{7h}^+\ge h,
\qquad
\operatorname{rowCount}(\mathfrak r_{p,h})
\le (1-\delta_p)h
\]

for all sufficiently large h. It then sets

\[
\kappa_p=\frac{\delta_p}{7},
\qquad
\dim W_{p,K}\ge\kappa_p K,\quad K=7h.
\]

The derived theorem is `WX_KREIN_PADIC_INTERSECTION.rank_lower`. WX03's fixed-prime scaling now imports this derived endpoint, rather than consuming a free rank-lower field.

The actual coefficient matrix used by WX04 is exposed as `coefficientMatrix` from the selected basis.

### Stronger specialization to the constructed WX01 matrix

The current WX01 residue package also proves that its selected matrix has rank at most p, although it has 2p² padded rows. WX01.Kernel_uncompiled.lean provides the stronger intersection estimate

[
dim(Vcapkermathfrak r_{p,h})gedim V-p.
]

WX02 Derived_uncompiled.lean now imports this result and adds `rank_lower_of_constructed`. For the concrete WX01 construction, with rowDensity (=1/2), it gives

[
hge2p
quadLongrightarrowquad
dim W_{p,7h}ge h-pge h/2
=rac1{14}K.
]

The generic row-count route remains available for an arbitrary WX01 input. The constructed-WX01 specialization is stronger: its threshold is (2p), rather than (4p^2). Both results are prepared Lean source and remain uncompiled.

## Dependency contract

- Inputs: WX_PADIC_RESIDUE_MAP; the actual source Krein-constraint subspace; its positive Gram property; the eventual residue-row density estimate.
- Downstream: WX_FIXED_PRIME_SCALING; WX_PRIME_LOCAL_SPECTRAL_LIMIT.
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## Remaining proof obligations

1. **Source dimension:** prove the literal constraint subspace has dimension at least h. The 4h-dimensional polynomial parameter space and 3h linear constraints give the intended count, but the coefficient-map injectivity and exact constraint map still need a native proof.
2. **Source positivity:** prove the actual Beukers quadratic form is strictly positive on every nonzero vector in this subspace. This is separate from the negative-moment kernel definition.
3. **Residue density:** derive the eventual bound on `rowCount` from the exact pole/jet matrix in WX01. The rank-nullity theorem does not prove this arithmetic estimate.
4. **Basis height:** construct a basis of the exact intersection with the numerator/denominator height control needed by the determinant estimates. Rational existence or arbitrary `Module.finBasis` selection does not imply the required height bound.
5. **Native work check:** compile the updated WX02 input and derived modules, together with the affected WX03/WX04 import closure, on an explicitly assigned native E: worker.

## Evidence boundary

- Parent FRONTDOOR retains its historical A-Tier evidence.
- The WX02 rank-nullity implication is prepared as Lean source, not natively compiled.
- The source dimension, positive Gram property, residue-row density, and basis-height estimates remain explicit obligations.
- No WX02 native work pass, kernel audit, final certification, database admission, or publication is claimed.
- No assistant-local Lean/Lake/kernel execution was performed.
