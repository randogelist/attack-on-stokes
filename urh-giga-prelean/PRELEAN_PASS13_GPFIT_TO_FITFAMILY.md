# PreLean pass 13 — GPFit itself supplies the full IsFitFamily

Base: 3de54a5a2aad9a542ab650675f1468afd797859a
Target: CX_GIGA_GP -> M_URH IntegratedPotential -> selectedUniversal
Mode: B-Tier / pre-lean

## Result: common-witness obstruction eliminated on paper

The earlier WX01 sub-obligation asked for one twist family θ carrying
both Data.GPFit θ and Data.IsFitFamily θ. This is unnecessary.
The stronger source-level route is:

  Data.GPFit θ -> Data.IsFitFamily θ

for the SAME θ. Therefore the existing Data.exists_gpFit witness can
be used directly by fit_deficiency_bound; no second existential twist
family and no witness-identification theorem are required.

## Proof, field by field

Let O : D.GPFit θ.

### 1. Coprimality

O.coprime is definitionally the coprimality field required by
Data.IsFitFamily.coprime.

### 2. Denominator budgets

For each lift index j choose the explicit budget

  γ_j(p) := gpLoose D p = rowBudget D p * log p.

O.proj j i supplies both required DenominatorLe estimates at the
smaller budget gpRowBudget D p * log p: one for goodLift, and one
for every rank-one pair's trivialLift.

gp_spare gives

  gpBeta D p + gpExtra D * gpUnit D p <= gpLoose D p,

where gpBeta = gpRowBudget*log and gpUnit = 9*crudeUnit*log.
Since gpExtra and gpUnit are nonnegative,
gpRowBudget*log <= gpLoose. DenominatorLe is monotone in its budget:
the exponential right side exp(d * card(r) * β) is monotone in β.
Thus both O.proj estimates upgrade to γ_j.

gpLoose_sum supplies the exact global budget:

  ∀ T, (∀ p∈T, p.Prime) -> Σ_{p∈T} γ_j(p) <= D.B₀.

This constructs Data.IsFitFamily.denominator_le j explicitly.

### 3. Ramified inverse-ratio height

O.inv i j p s hram is exactly

  ||i(p.ratio ((θ i).powTwist j) s)^(-1)||
    <= exp(9 * crudeUnit(i.1,D) * log(i.1)).

Define e(p)=9*crudeUnit(p,D)*log p.
The existing prime_budgets estimate in
RHRed.AHVRSeven.Spine.A01 proves for every finite prime set T:

  Σ_{p∈T} e(p) <= D.x^999.

That estimate is the second conjunct of the existing private
prime_budgets proof; its derivation uses the factorization/log-prime
sum, the geometric-series estimate and the established data bounds.
Expose that exact conjunct as a public helper in the pre-lean attachment
(or copy its short proof into the attachment module).

HeightLe.of_le then gives

  HeightLe (D.x^999)
    (fun i => (p.ratio ((θ i).powTwist j) s)^(-1)),

which is exactly Data.IsFitFamily.height_le.

Therefore O supplies every field of Data.IsFitFamily θ.

## Consequence for the GIGA attachment

Instantiate O using the existing Data.exists_gpFit D and set

  o := gpFit_to_isFitFamily O.

Then choose

  A := Finset.univ : Finset D.LiftIndex,
  d := (D.rowDim : ℝ) * ((D.r : ℝ) + D.k).

Since LiftIndex = Set.Icc 1 D.m, its finite cardinal is D.m.
The chosen γ_j is independent of j, so

  projectionCost o A d p
    = d * D.m * gpLoose D p
    = gpProjection D p.

This is now an unconditional source-level consequence of the existing
GPFit witness, not a conditional common-witness claim.
nativeGIGA_local_fits_fit_row therefore gives the exact local row
comparison with e(p)=gpIndex D nt p for the SAME prescribed scalar
and SAME native certificate.

## Remaining mathematical gap — not hidden by this reduction

The fit-family and projection-cost interface is now closed on paper.
It still does NOT prove IntegratedPotentialControlled.
The residual estimate from fit_deficiency_bound contains:

  inverseCost + R/2 + Σ correction + d * card(A) * B₀.

To derive the frozen M_URH bound, one must construct the actual
ramified-use list and auxiliary polynomial P (or prove the zero-cost
specialization is valid), control the correction sum, and identify the
same scalar's norm data with the signed M_URH integrated potential.

In particular, W_GP=A0*Zplus and the dyadic scalar 2^(-Z) are not
interchangeable. The exact normalization/quotient bridge remains open.

## WX register update

WX01 — fixed-scalar analytic identity and residual-to-integrated-potential
comparison. The fit-family existence, denominator budgets, height field,
and exact projection-cost match are now B-Tier-closed subbridges.

WX02 — RowCalibration for the actual selectedUniversal obstruction rows.

WX03 — exact two-way Coverage for the selected receiver.

## Evidence

- GPFit -> IsFitFamily: complete on-paper field-by-field derivation;
- exact projection identity: complete on paper;
- no Lean theorem for the new composition has been compiled;
- no worker assignment or CI submission;
- no CX-only URH implication established.

Remaining WX endpoints: 3.
