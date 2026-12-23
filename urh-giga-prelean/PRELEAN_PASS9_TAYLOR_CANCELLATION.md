# PreLean pass 9 — isolate the Taylor-coefficient cancellation endpoint

Branch: main
Target: CX_GIGA_GP -> FiniteArithmeticBound A -> GRAND_RH_on U -> selected URH
Mode: B-Tier / pre-lean
Base: 721f8049eb6befd17b0f64d69e68346fe96e15e4

## 1. Exact native equivalence already available

`GrandRHArithmeticSkeleton` defines

  T(A,D,k) = poleTaylorCoefficient(A,D,k)
    - 5 * sum_{2 <= n <= floor(exp(4*k))}
        vonMangoldt(A,D,n) / n^3 * laguerreOne(k,5*log n).

`GrandRHPrimeTail` and `GrandRHLaguerreEnvelope` establish the following
source-level chain:

  PrimeLaguerreIdentity A
  + AbsolutePrimeMomentSummability A
  + LaguerreTailEnvelope A
      -> ExponentialTail A
      -> BoundedDifference(taylorCoefficient, finitePrimeLaguerre)
      -> (Subexponential finitePrimeLaguerre
          iff Subexponential taylorCoefficient).

The project has also derived the scalar Laguerre envelope and a native
omitted-tail bound with ratio 677/1000. The coefficient identity itself
can be derived from an ordinary Euler-Cayley germ, scalar Laguerre
expansion, absolute prime moment and a holomorphic continuation package
via `primeLaguerreIdentity_of_eulerGerm`.

Thus the finite arithmetic endpoint can be replaced, without changing
its strength, by the Taylor-coefficient endpoint once these named
analytic inputs are supplied.

## 2. Crucial distinction: tail control is not cancellation

The tail theorem controls only the difference between the finite
prime-Laguerre statistic and the Taylor coefficient. It does not bound
either sequence subexponentially.

The global termwise Laguerre envelope is of size

  (5/4) * 5^k * absolutePrimeWeight(A,D,n).

This gives at best a base-5 exponential majorant for the raw prime sum.
It cannot prove the required estimate for every base b>1.

The remaining RH-bearing content is cancellation in

  poleTaylorCoefficient - 5 * truncatedPrimeLaguerreSum.

Any proposed estimate that takes absolute values before this subtraction
and obtains only C*5^k is insufficient.

## 3. Exact GIGA source comparison

The native CX certificate gives, for every GIGA Data D_G and the same
prescribed scalar Wstar(Q,D_G):
- algebraicity of Wstar;
- archimedean conjugate bounds;
- all finite-place local norm bounds;
- an exact rounded prime table
  kappa(p)=floor([Q(Wstar):Q] * gpTableCost(D_G,nt,p)/log p);
- exact denominator saturation `GIGA_GP b kappa`.

`gpTableCost = 2*gpIndex + gpProjection` is exact, and
`NativeCertificateData.nativeGIGA_local_bound` exposes the same local
bound without losing the prescribed scalar.

However, the Grand-RH datum A.Datum carries independent fields:
`vonMangoldt`, `poleFactor`, `standardL`, and `hardyOrder`. No inspected
declaration identifies these with Wstar, gpTableCost, or the GIGA table.

The necessary transfer is not merely a comparison of nonnegative prime
weights. It must identify the Taylor coefficient or prove an exact
cancellation estimate after the pole term and truncated Laguerre sum
are combined.

## 4. Automorphic coverage is a separate quantifier obligation

`FiniteArithmeticBound A` quantifies over every `D : A.Datum`.
`ExactAutomorphicCoverage A U` maps every number field, every degree
n>=1, and every cuspidal representation in U into an A datum, with
literal equality of standard L-functions.

Therefore a single GIGA Data instance, or even the family of quadratic/
cyclotomic GIGA fields, cannot serve as A unless an exact all-automorphic
coefficient realization is constructed. A smaller universe or vacuous
automorphic type would not meet the intended theorem.

## 5. Refined active WX endpoints

WX01 — exact coefficient/Taylor realization:
Construct one `AutomorphicData A` with the exact standard L-functions
and prove the GIGA scalar/table encodes its `vonMangoldt` coefficients,
pole factor and Taylor coefficients with matching normalization.

WX02 — Taylor cancellation bound:
From the prescribed-scalar native GIGA certificate derive, for every
datum D and every b>1, a constant C(D,b) such that

  norm(taylorCoefficient A D k) <= C(D,b) * b^k

for all k. The proof must retain the cancellation and cannot use only
the absolute 5^k Laguerre envelope.

WX03 — analytic Euler/Taylor providers:
Construct the exact Euler-Cayley germ, scalar Laguerre expansion,
absolute prime moment and continuation/pole analyticity for the same A.
Existing conditional exchange/tail theorems are reusable.

WX04 — universal coverage and selected family:
Construct exact coverage of the intended all-number-field, all-degree
automorphic universe and the common selected-family/Hecke/motivic
realization; eliminate `RHAX00_FAMILY_DATA` rather than importing it.

## 6. Receiver composition

With WX01-WX04, the already existing source chain is:

  TaylorSubexponential
    -> FiniteArithmeticBound
    -> GRAND_RH_CONDITIONAL_FORMAL_CLOSURE
    -> GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL
    -> GrandDirect.universal_of_grand
    -> UNIVERSAL_RH selectedUniversal.

The final two receivers are already source-available. The supplier
construction is not.

## Evidence

- Exact source declarations inspected at the base commit.
- This pass is a mathematical/source audit; no Lean compilation.
- No worker request or CI submission.
- No WX endpoint promoted to BX.
- No CX-only URH theorem established.

Remaining WX endpoints: 4.