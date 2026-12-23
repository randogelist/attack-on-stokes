# PreLean pass 12 — common GPFit / IsFitFamily witness and exact certificate reuse

## 1. Source cross-inference

The source definitions now show a concrete common-witness construction path.
`Data.GPFit θ` contains:

- coprimality for the same twist θ;
- both local denominator estimates for every lift and rank-one pair,
  with the sharper budget `gpRowBudget D p * log p`;
- the local ramified inverse-ratio estimate.

`Data.IsFitFamily θ` contains:

- the same coprimality;
- the same two denominator estimates, packaged by a per-lift budget
  whose sum over finite prime sets is at most B₀;
- the global `height_le` condition for the ramified inverse ratios.

The two existing existence proofs `Data.exists_gpFit` and
`Data.exists_isFitFamily` use the same underlying twist-selection
construction (`exists_mFoldTwist_selmerLengthLe`) but are separate
existential proofs. Their witnesses must not be identified by proof
irrelevance or by having the same source ingredients.

## 2. Explicit common-witness target

Construct one θ with:

    oGP : Data.GPFit θ
    hHeight : ∀ j p s, p.IsRamified →
      HeightLe (D.x^999) (fun i => (p.ratio ((θ i).powTwist j) s)⁻¹)

Then define the IsFitFamily denominator budget explicitly by

    γ_j(p) := gpLoose D p = rowBudget D p * log p.

`gp_spare` gives `gpRowBudget * log ≤ gpLoose`; monotonicity of
`DenominatorLe` upgrades both GPFit local estimates. `gpLoose_sum` gives
`Σ_{p∈S} γ_j(p) ≤ B₀` for every finite prime set S. The supplied
`hHeight` is exactly the remaining `IsFitFamily.height_le` field.

This produces `IsFitFamily θ` and retains `GPFit θ` for the SAME θ.

## 3. Exact projection-cost identity

`LiftIndex = Icc 1 D.m`, hence `card LiftIndex = D.m`.
With `A = Finset.univ` and

    d = D.rowDim * (D.r + D.k),

the explicit γ_j above gives

    projectionCost o A d p
      = d * Σ_{j∈A} gpLoose D p
      = rowDim * (r+k) * m * rowBudget D p * log p
      = gpProjection D p.

Do not include the factor m in d again; it is already the cardinality
of the full lift-index set.

Together with `e p = gpIndex D nt p`, the native certificate local bound
matches the exponential cost factor in the row estimate. It does NOT by
itself prove the full `W_row` field consumed by `fit_deficiency_bound`,
which is

    ‖i(Wstar)‖ ≤ ‖i(inverseProduct θ t u)‖ * exp(2*e p + projectionCost).

The extra `‖i(inverseProduct ...)‖` factor and its exact occurrence list
must be handled using the same GPFit inverse-ratio witnesses. The common
θ construction is needed precisely to retain those witnesses; the
projection identity alone is insufficient.

## 4. Adapter correction: one denominator/table only

`ActualGIGAFitAdapter.lean` has been revised to receive the fixed-scalar
CX premise and obtain `NativeGIGAData` directly from
`nativeGIGADataOfCX hCX Q D`. It now also requires both `gpFit : D.GPFit θ`
and `fit : D.IsFitFamily θ` as fields over the SAME stored θ, so the
inverse-ratio witnesses cannot silently come from a different twist.

The adapter no longer stores a second independent `a,b,κ,s,σ` or a
separate `fit_table_saturated` premise. The fit-deficiency theorem uses
the exact certificate fields:

- `N.b`, `N.κ`;
- `N.s`, `N.σ`;
- `N.a`, `N.norm_relation`;
- `N.exact_GIGA`, `N.denominator_pos`, `N.prime_support`, `N.reduced`.

This removes the avoidable same-table matching obligation from the adapter.
It does not remove the need for the common θ, auxiliary P, and the actual
provider-row comparison.

## 5. Remaining principal bridge

Even after the common fit witness and exact projection identity, the
residual estimate must be transferred to the frozen M_URH integrated
potential:

    T_j(k²) ≤ 200*k³.

The CX scalar is `Wstar=A0*Zplus`; the M_URH positive-sign encoding
`2^(-Z)` is a different scalar. The current source does not identify them.
A controlled quotient/normalization theorem or a direct same-scalar
integrated-potential estimate is still required. Do not substitute the
dyadic scalar into the GIGA certificate.

## Status

- GPFit local denominator data: existing source endpoint.
- GPFit → IsFitFamily denominator upgrade: on-paper route via `gp_spare`,
  `gpLoose_sum`, and DenominatorLe monotonicity, conditional on retaining
  the same θ and its global height witness.
- Native local exponent → full W_row: still open because the fit receiver
  includes the additional inverseProduct norm factor.
- Common θ retaining global height: construction still needs one combined
  existence proof; separate existential witnesses are insufficient.
- Exact projection identity: derived on paper under the common θ.
- Adapter duplicate denominator/table fields: removed in source.
- GIGA residual → M_URH integrated potential: WX, open.
- RowCalibration and Coverage: WX, open.
- No new Lean build or kernel verification.