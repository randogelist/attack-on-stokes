# KINGS_THEOREM conditional spine

Source construction: prepared, not compiled. The frozen KINGS_THEOREM_TARGET
definition in NATIVE_PACKAGE/Core_uncompiled.lean is unchanged.

Each KX subpackage exposes SUB_PACKAGE_MAIN.lean, which imports its own
main-endpoints/Endpoint_uncompiled.lean. Actual supplications reside in
numbered supplication folders. Cross-package calls use public facades.
No research axiom declarations, sorry, or admit are introduced.

| Node | Public theorem | Explicit residual input |
| --- | --- | --- |
| KX01 | kx01_of_growth | MaximalDigitGrowth |
| KX02 | kx02_of_band_extraction | RelativeBandExtraction |
| KX03 | kx03_of_nodes | LinearDominanceFromBounds, TaylorSmallFromGrowth |
| KX04 | kx04_of_isolation_and_descent | DerivativeDescent |
| KX05 | kx05_of_nodes | none beyond KX01 and KX04 |
| KX06 | kx06_of_cardinal_bounds | DirichletIndexCardinality, IndependentFamilyLowerBound K, GeneratedFieldUpperBound K |
| KX07 | kx07_of_nodes | full FRONTDOOR Statement provider |

Direct source reuse: ax04_worker03_outer_norm_summable (all sigma);
arithmeticCertificate_of_variable_tail, variableTerm_le_weight_denom,
value_sub_finitePrefix_bounds and cutoff_le_weight from FRONTDOOR;
AX01_CLOSURE, ax02_native.zero and AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_native.
The original FDSP_2 capstone is not a hypothesis. Neither the final KINGS
proposition nor algebraic independence nor countable polynomial fibers are
assumed as top-level inputs. KX03, KX04, KX05 contain real assembly proofs.

The main target takes nine explicit mathematical inputs (including the
parent statement provider). The optional survivor geometry companion
kx07_with_geometry has a separate CountableRemovalGeometry obligation;
it is not part of the frozen main target or required for its conditional
closure. The parent compactness, perfection, and anchor remain parent properties.

Zero-based indexing: first digit index j uses denom b (j+1), L-value shift j+1,
and the tail begins at j+1. RelativeShiftBand uses the actual AX03 shift index r.
All late-digit estimates in KX03 use r=j+1.

Exact native work target (only after separate worker assignment):
  package: Irrationality-operator
  target: +FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Target_Theorem:leanArts
  endpoint: NumberTheory.FrontdoorSpecialisation2.Kings.KINGS_THEOREM

PREPARED_CONDITIONAL_SOURCE is not KINGS_THEOREM_CONDITIONAL_FORMAL_CLOSURE.
The latter requires a matching native work pass of this exact endpoint.

## Reduced conditional source route

A separate `Reduced_Target_Theorem.lean` preserves the frozen target and the
original nine-input conditional receiver. Five inputs now have source-level
provider candidates: MaximalDigitGrowth, RelativeBandExtraction,
DirichletIndexCardinality, IndependentFamilyLowerBound K, and
GeneratedFieldUpperBound K (the last in the actual countable-K scope).
These are candidate proof bodies, not native work passes.

* KX01 reuses AX05's geometric denominator comparison at σ = 1/4, where
  the exponent is exactly one, independent of the full maximal digit family.
* KX02 reuses the quantitative AX03 remainder and obtains a factor-three band.
* KX06 lifts the L-family into the generated intermediate field, uses the
  modulus-one primitive character to identify the index cardinality,
  and bounds the generated field using countability.

The reduced receiver consumes four explicit inputs: the parent FRONTDOOR
statement, LinearDominanceFromBounds, TaylorSmallFromGrowth, and
DerivativeDescent. An optional direct parent-source receiver imports
`NumberTheory.Frontdoor.frontdoor_native` and consumes only the latter three.
The source is uncompiled. Do not treat any candidate as discharged in the
evidence register.

Exact reduced work target:
`+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Reduced_Target_Theorem:leanArts`

## KX04 derivative-descent provider candidate

The new supplication proves strict partial-derivative degree descent from
`MvPolynomial.coeff_pderiv`: every monomial of the derivative comes from
a monomial of the parent with total degree increased by one. A variable
in the parent support produces a nonzero derivative coefficient because
the coefficient is multiplied by a nonzero positive integer in C.
The remaining branch is a nonzero constant via
`MvPolynomial.vars_eq_empty_iff_eq_C`.

The exact `DerivativeDescent` contract is retained. The candidate
`kx04_derivative_descent_candidate` removes it as an external argument
of the new `KINGS_THEOREM_analytic_reduced` receiver. The optional direct
parent-source receiver `KINGS_THEOREM_two_analytic_bridges` takes just
`LinearDominanceFromBounds` and `TaylorSmallFromGrowth`.

The original nine-input capstone and four-input reduced target remain
unchanged. This is a new source candidate, not a work pass.

Future native target, separately bound to its published source:
`+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.AnalyticReceiver_uncompiled:leanArts`

## Coarse first-pass route

The operator requested a coarse conditional closure before detailed discharge.
The isolated `NATIVE_PACKAGE/COARSE` subtree now contains the broad conditions,
the countable real exceptional-set receiver, and final capstone. Its only
project import outside that subtree is the frozen Core_uncompiled vocabulary.
The original nine-input target and reduced candidates are retained.

The public theorem `KINGS_THEOREM_COARSE` has five explicit inputs:
CoarseParentFrontdoor, CoarseCodeAdmission, FullRangeSummability,
CoarseFullCodeIndependence K, and TrdegTransfer K. No final theorem or
unconditional algebraic independence is inserted as an axiom.
The coarse full-code independence input deliberately packages KX02–KX04.

Exact first-pass native target:
`+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Coarse_Target_Theorem:leanArts`

Classification: PREPARED_CONDITIONAL_SOURCE_UNCOMPILED. Matching native
work evidence is required before emitting a conditional formal closure sign.

## Active aligned construction

See [ALIGNED_SPINE.md](ALIGNED_SPINE.md). The seven original folders supply
the exact five coarse conditions through the new lightweight public contracts.
The coarse capstone has a source-bound operator-reported native pass; the
aligned conditional source requires its own work check.
