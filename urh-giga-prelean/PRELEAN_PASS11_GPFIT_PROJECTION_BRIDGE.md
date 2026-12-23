# PreLean pass 11 — reuse GPFit to construct the exact projection-cost witness

Base: 1cfa5c273746f6c40faba732a15ad5f5e3d6a3a3
Target: CX_GIGA_GP -> M_URH IntegratedCubicBound -> selectedUniversal
Mode: B-Tier / pre-lean

## 1. New source-level bridge

`Data.GPFit θ` in `RHRed.GIGAGP_E01.Spine.Definitions` already supplies,
for every lift index j and p-adic place i, BOTH denominator estimates
used by `Data.IsFitFamily`:

- `DenominatorLe ... goodLift ... (gpRowBudget D p * log p)`;
- the rank-one/trivialLift `DenominatorLe` with the same bound;
- coprimality and the ramified inverse-ratio local estimate.

`Data.IsFitFamily θ` asks for the same two DenominatorLe statements,
but packages them using a chosen budget function γ_j with
`sum_{p in S} γ_j(p) ≤ B₀`, plus the global `height_le` condition.

This means the local denominator portion of IsFitFamily is already
provided by GPFit, on the SAME θ, up to increasing its budget.

## 2. Exact budget enlargement

Define the larger budget

  γ_j(p) := gpLoose D p = rowBudget D p * log p,

independently of j.

The source endpoint `gp_spare` gives

  gpRowBudget D p * log p ≤ rowBudget D p * log p

for primes p (indeed it includes a positive reserve).

`DenominatorLe` is monotone in its real budget parameter: if β₁ ≤ β₂,
then the bound `exp(d * (card r * β₁))` implies the corresponding bound
with β₂. Therefore both GPFit denominator estimates upgrade to the
larger γ_j(p).

The existing `gpLoose_sum` theorem gives, for every finite prime set S,

  Σ_{p∈S} γ_j(p) = Σ_{p∈S} gpLoose D p ≤ D.B₀.

Thus the denominator witness required by `IsFitFamily` can be chosen
explicitly, rather than accepted from an arbitrary existential choice.

## 3. Exact projection-cost identity

`LiftIndex` is `Set.Icc 1 D.m`, so its finite cardinal is D.m.
Choose A = Finset.univ and

  d := (D.rowDim : ℝ) * ((D.r : ℝ) + D.k).

Using the explicit γ_j above,

  projectionCost o A d p
    = d * Σ_{j∈A} γ_j(p)
    = rowDim * (r+k) * m * rowBudget(D,p) * log p
    = gpProjection D p.

This corrects the earlier pass-4 parameter placement: the factor m is
already supplied by `card LiftIndex`; it must NOT be included again in d.

Consequently, once a common θ is supplied with both GPFit and the
IsFitFamily height condition, `NativeCertificateData.nativeGIGA_local_fits_fit_row`
gives the exact deficient-prime row comparison with e(p)=gpIndex(D,nt,p).

## 4. Common-witness issue remains explicit

`Data.exists_gpFit` and `exists_isFitFamily` are separately available.
Their source constructions use the same Selmer/twist ingredients, but
the source audit has not established a single theorem returning one θ
with BOTH structures simultaneously. Do not combine two unrelated
existential θ values.

The next narrow construction is a shared-witness variant of the
`exists_gpFit` proof that also retains the `height_le` field from
`exists_isFitFamily`. The denominator witnesses can then be replaced
by the explicit larger γ_j above.

## 5. Remove duplicated denominator/table assumptions

`ActualGIGAFitAdapter` currently stores a separate b, κ, s, σ, a and
`fit_table_saturated : GIGA_GP b κ`. This duplicates data already
present in `NativeGIGAData D W` and leaves an avoidable matching premise.

CORRECTION: the next adapter revision should take one
`N : NativeGIGAData D (Wstar Q D)` and use `N.b`, `N.κ`, `N.s`, `N.σ`,
`N.a`, `N.norm_relation`, and `N.exact_GIGA` directly. This makes the
denominator saturation and norm relation literally the certificate's
own witness, rather than a second table plus an equality to prove.

## 6. What this does NOT prove

- `GPFit` does not by itself establish the global `HeightLe` field of
  `IsFitFamily`; the common θ/height construction must be retained.
- The exact local row comparison and projection cost do not yet imply
  the M_URH integrated cubic bound.
- `W_GP = A0*Zplus` is not identified with the dyadic M_URH scalar
  `2^(-Z)`; a controlled quotient/normalization bridge remains required.
- RowCalibration and two-way selectedUniversal Coverage remain open.

## Active WX register

WX01 — common GPFit/IsFitFamily witness, fixed-scalar coupling and
uniform residual-to-integrated-potential estimate.

WX02 — RowCalibration for the actual selectedUniversal obstruction rows.

WX03 — two-way Coverage between calibrated rows and selectedUniversal.

## Evidence

- Existing source endpoints inspected: GPFit, gp_spare, gpLoose_sum,
  gpProjection, LiftIndex, IsFitFamily, fit_deficiency_bound.
- Exact projection identity derived on paper under the common-witness
  condition above.
- No new Lean module compiled; no worker assignment or CI submission.
- No endpoint promoted to BX until the shared-witness derivation is
  complete in source and its hypotheses are discharged.

Remaining WX endpoints: 3.