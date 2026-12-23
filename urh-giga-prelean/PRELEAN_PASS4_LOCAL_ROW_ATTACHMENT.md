# PreLean pass 4 — exact native local-row attachment

## Source facts recovered

The fixed-scalar CX endpoint supplies one NativeGIGACertificate D Wstar.
Its exact p-adic field is:

    ∀ i : PrimePadicIso,
      ‖i.2 Wstar‖ ≤ exp (gpTableCost D nt i.1.val)

The E01 cost is definitionally:

    gpTableCost D nt p = 2 * D.gpIndex nt p + gpProjection D p

Hence, if an actual M_URH fit-family projection witness satisfies

    projectionCost o A d p = gpProjection D p

then the native certificate gives the exact deficient-prime row comparison
needed by fit_deficiency_bound, with e p = D.gpIndex nt p.

This is exposed as
GPArithmetic.nativeGIGA_local_fits_fit_row in
URHGIGAPreLean/NativeCertificateData.lean.

## Why the remaining projection match is concrete

The underlying Data.IsFitFamily stores, for each lift index j, a local
denominator function γ_j with
- Σ_{p∈T} γ_j(p) ≤ B₀ for every finite prime set T;
- the corresponding DenominatorLe estimate at every p-adic place;
- a height bound for ramified inverse ratios.

The GIGA E01 Data.GPFit stores the stronger local denominator estimates
with exact cost gpRowBudget(D,p) * log p, and the source construction
exists_isFitFamily uses denominatorLe_rowBudget to build the
IsFitFamily denominator witnesses. The global sum is bounded by the
existing gpLoose_sum.

For the intended full lift set A = Finset.univ and
d = D.rowDim * D.m * (D.r + D.k), the desired identity is:

    projectionCost(o,A,d,p)
      = d * Σ_{j∈A} γ_j(p)
      = D.rowDim * D.m * (D.r + D.k)
          * rowBudget(D,p) * log p
      = gpProjection(D,p).

This identity still requires an authenticated canonical IsFitFamily
witness with those exact γ_j; it is not true for an arbitrary
IsFitFamily, whose γ_j are only constrained by their total B₀ budget.

## Immediate fit-deficiency specialization

If the projection identity is supplied, use:
- the actual prescribed scalar Wstar;
- the exact native denominator b and table κ;
- t = ∅, so inverseProduct = 1 and inverseCost = 0;
- auxiliary polynomial P = 1 and archimedean allowance R = 0;
- e p = gpIndex(D,nt,p).

Then the native local bound supplies hrow; all P bounds are trivial.
The existing fit_deficiency_bound can be applied without reconstructing
the local norm argument.

However, the current ActualGIGAFitAdapter has its own fit_table_saturated
field. That field is not yet proved to be the same b,κ pair extracted from
CX_GIGA_GP; an explicit equality/matching construction is still required.
Even after that matching, GIGA_GP b κ implies residual(b,κ)=1. Thus this
specialization proves a zero-defect statement for the same algebraic
scalar; it does not yet bound the M_URH integrated potential.

## Still missing: the scalar/provider identity

The M_URH receiver uses

    T_j(k²) = - Σ_{r<k²} Σ_{2≤m≤r}
               h(j,m) / (200 * 2^(ceil(log₂ m)+L)).

To transfer GIGA to this receiver, the exact norm denominator b of
Wstar(Q,D) must be shown to encode this same signed aggregate, for
example by an identity or proved inequality of the form

    2*T_j(k²) ≤ log(b) / card(s)

with all indices, scales, and normalization factors matched. No such
identity is currently present in the inspected sources. The separate
dyadic encoding scalar cannot be substituted for Wstar.

## Formal status

- Exact CX certificate field extraction: prepared in NativeCertificateData.lean.
- Native local estimate → fit row comparison: prepared conditional on exact
  projection-cost matching.
- Projection-cost matching for canonical fit family: WX01 sub-obligation.
- Same-scalar norm denominator → frozen integrated potential: WX01 remains open.
- RowCalibration and two-way Coverage: WX02 and WX03 remain open.
- New package compilation: not yet performed.
- CX-only URH implication: not established.