# PreLean pass 8 — direct finite-Laguerre route versus six-link O02

## Existing direct receiver

`GIGAFiniteLaguerreBridge.lean` identifies a second route that bypasses
the six-link O01/O02 tower:

    FiniteArithmeticBound A
      -> GRAND_RH_on U
      -> GrandDirect.universal_of_grand
      -> UNIVERSAL_RH selectedUniversal

The existing endpoint is
`GrandRHArithmeticSkeleton.GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL`.
It requires exact automorphic coverage, forward analytic conditions, and
the finite arithmetic bound.

## Exact arithmetic statistic

For each automorphic datum D and cutoff k:

    finitePrimeLaguerre A D k
      = poleTaylorCoefficient A D k
        - 5 * Σ_{2≤n≤primeCutoff k}
            vonMangoldt_A(D,n) / n^3 * laguerreOne(k,5 log n)

The required bound is:

    ∀ D, ∀ b>1, ∃ C≥0, ∀ k,
      ‖finitePrimeLaguerre A D k‖ ≤ C * b^k.

This is a precise finite-prime arithmetic target and avoids proving
Dedekind Riesz estimates for every field separately.

## GIGA comparison needed

The native GIGA certificate supplies:
- a fixed scalar Wstar for each GIGA Data instance;
- algebraicity and conjugate/finite-place bounds;
- a rounded prime table `κ p = floor(card(s) * gpTableCost(D,nt,p) / log p)`;
- `gpTableCost = 2*gpIndex + gpProjection`;
- exact `GIGA_GP b κ` denominator saturation.

To derive `FiniteArithmeticBound A`, one must construct a uniform
assignment from each automorphic datum `D_A : A.Datum` to a GIGA
parameter/data pair `(Q,D_G)` and prove:

1. the actual von Mangoldt coefficients of `D_A` are dominated by the
   GIGA prime-row/table readout with the same prime normalization;
2. the Laguerre kernel and cutoff weights preserve a subexponential bound;
3. the pole Taylor coefficient is controlled by the same data and does
   not introduce an uncontrolled term;
4. constants may depend on the automorphic datum, but the estimate is
   uniform in k and valid for every datum in A.

No existing theorem inspected establishes this map. The GIGA prime table
is not automatically the finitePrimeLaguerre coefficient sequence.

## Comparison with O02

- O02 route: GIGA CM/cyclotomic data must be related to arbitrary Galois
  tower stages and yield the Dedekind `fieldWeight` Riesz lower bound.
- Finite-Laguerre route: GIGA data must control all finite prime-Laguerre
  sequences in the universal automorphic datum A.

The finite-Laguerre route is shorter at the receiver level and avoids the
tower embedding/cofinality issue. Its arithmetic input is broader in
automorphic scope: it must hold for every datum in A, not only CM
cyclotomic fields.

## Existing theorem-name correction

`GIGAFiniteLaguerreBridge.lean` had a duplicate declaration name for the
generic and selected-family constructors. The generic constructor is now
named `universal_of_CX_GIGA_GP_via_finite_laguerre`; the selected wrapper
retains `selected_URH_of_CX_GIGA_GP_via_finite_laguerre` and calls the
generic theorem.

This is a source-level correction, not a compilation result.

## Status

- Direct Grand receiver: existing endpoint reused.
- Generic/selected composition: prepared as PreLean.
- FiniteArithmeticBound from GIGA: WX, not proved.
- Exact automorphic coverage and forward conditions: explicit suppliers.
- Selected-family datum dependency: still needs reconciliation.
- O02 compact prime-error/Dirichlet reuse: separate route, does not give
  nonabelian Galois Dedekind RH.
- No CX-only URH theorem established; no native build submitted.