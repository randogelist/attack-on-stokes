# O02 field-realization audit — GIGA parameters versus Dedekind tower

## Finding

The current `GIGAFieldEncoding` interface is too permissive: its `primeRowTransfer`
field can conceal the entire number-field comparison. The underlying GIGA
`Data` is not an arbitrary number-field datum.

`New.Data.AdmissibleData` constructs:

- `Parameters.K` from the quadratic-field/CM datum associated with prime d;
- `Data.E := P.E D.s`, the cyclotomic CM extension attached to that base;
- `Data.cycloConductor := D.N₁ * P.d`;
- a cyclotomic extension over the fixed imaginary-quadratic base.

The GIGA row system, its prime table, and `gpPplus` are built from this
CM/cyclotomic data. The O02 receiver, by contrast, quantifies over an
arbitrary cofinal tower of finite Galois number fields and uses the actual
Dedekind split-prime row `fieldWeight K`.

## Consequence for O02

A generic `GIGAFieldEncoding Wstar T` is not yet a construction. It must
exhibit a compatible field realization at each admissible stage, not merely
an unrelated GIGA `Data` object plus a theorem-shaped transfer premise.

At minimum the attachment must expose:

1. the quadratic CM base `P.K` associated with the GIGA Parameters;
2. the cyclotomic CM field `D.E` associated with the chosen data scale;
3. an explicit field equivalence or embedding identifying the O02 stage
   `T.stage j` with the field whose prime row is controlled by GIGA;
4. a proof that the GIGA prime readout controls the exact
   `fieldWeight (T.stage j).K` with the Riesz lower bound
   `N/2 - C*N^a` at fourth-power cutoffs;
5. cofinality in the actual O02 tower.

## Obstruction: cyclotomic cofinality is not enough

The fields `D.E` are cyclotomic extensions of an imaginary-quadratic base.
They do not automatically form a cofinal tower for all finite Galois
extensions of Q. In particular, an abelian/cyclotomic tower cannot simply
be declared cofinal for arbitrary nonabelian Galois fields.

Therefore one cannot select a cyclotomic tower and invoke `Tower.covers`
for every number field. The tower's `occurs` field must be genuinely proved.

## What can be reused

- `NativeGIGACertificate` supplies the exact fixed-scalar algebraic,
  archimedean, local p-adic and denominator-table data.
- `gpTableCost = 2*gpIndex + gpProjection` is an exact local cost split.
- `gp_index_only`, `gpLoose_sum`, and `gp_rows_bound` are reusable
  arithmetic estimates.
- `O02_iff_field_riesz` identifies the exact Riesz target.
- `O02_of_field_riesz` and `galois_grh_of_O02` complete the receiver once
  the genuine field-row estimate is available.

These endpoints do not supply the missing field equivalence or the
Dedekind field-weighted lower bound.

## Required revision to GIGAFieldEncoding

Do not leave the whole issue hidden in:

    primeRowTransfer : NativeGIGACertificate ... -> FourthAt ...

Split it into named fields:

- `stageFieldRealization`: the actual GIGA cyclotomic field is identified
  with (or embeds compatibly into) the O02 stage;
- `primeReadoutComparison`: GIGA prime data dominate the exact Dedekind
  split-prime/fieldWeight readout;
- `rieszLowerBound`: the main term, exponent and fourth-power cutoff are
  derived from that comparison;
- `cofinalRealization`: these constructions exist on an unbounded set of
  actual tower stages.

Only the final `rieszLowerBound` should have type `FourthAt`.

## Alternative O02 routes

The existing `FieldLevels` equivalence also permits the route through
`FieldFourth` or `MeanLower`. The latter uses `fieldError` and `prefix`.
These are equivalent receiver representations, not weaker conclusions.

The project has a separate classical `RHRedPrimeRoot.radialRH` endpoint.
It concerns the classical Riemann hypothesis and does not by itself prove
Dedekind RH for every finite Galois field. It cannot replace O02 without
an additional, proved transfer theorem.

## Evidence status

- GIGA source definitions and O02 field-row definitions inspected.
- No existing theorem found identifying arbitrary O02 tower stages with
  the GIGA cyclotomic CM fields.
- No GIGA-to-`fieldWeight` Riesz lower-bound theorem found.
- O02 remains the principal WX bridge.
- No Lean compilation or proof promotion performed.