# O02 GIGA PreLean: exact Riesz interface

Target: derive O02 from CX_GIGA_GP without assuming any RH statement.

## Exact receiver-side endpoint

The existing source proves:

- `O02_iff_field_riesz`: `CX_PNT_SPLIT_FOURTH T ↔ FieldLevels T`.
- `O02_of_field_riesz`: `FieldLevels T -> CX_PNT_SPLIT_FOURTH T`.
- `galois_grh_of_O02`: `TowerBackground T`, `GaloisContinuations`, and
  `CX_PNT_SPLIT_FOURTH T` imply `GALOIS_DEDEKIND_RH`.
- `FieldBackground.onTower` and `.continuations` supply the first two
  arguments from one standard field background.

`FieldLevels T` is:

    UnboundedLevels (fun j =>
      FieldFourth (T.stage j).K (exponent j))

`FourthAt K a` is the fourth-power Riesz lower bound for the actual
`fieldWeight K`, with a field-dependent constant and eventual quantifier.
`FieldFourth` is its source-level comparison form. This is the exact
RH-bearing arithmetic target; it is not merely a generic prime abundance
or a pointwise denominator estimate.

## Existing GIGA information

The fixed-scalar native certificate gives, for its own `Data D` and
prescribed scalar `Wstar Q D`:

- algebraicity of Wstar;
- archimedean conjugate bounds;
- local p-adic norm bounds with exponent
  `gpTableCost D nt p = 2 * gpIndex D nt p + gpProjection D p`;
- a full reduced rational norm denominator and exact exponent table;
- `GIGA_GP b κ`, hence exact residual denominator one.

The E01 arithmetic also proves `gpLoose_sum`, `gp_rows_bound`,
`gp_table_exists`, and `gp_index_only`.

These estimates concern the abstract Selmer/GIGA `Data D`, its lift rows,
and its prime-exponent table. The O02 Riesz target concerns the actual
Dedekind field `K`, its ideal-count row `fieldWeight K`, and the weighted
Riesz sum `riesz (fieldWeight K) (m^4)`.

## Exact missing map

No inspected existing endpoint constructs, from a finite Galois number
field K, a GIGA `Parameters`/`Data` instance and proves that its native
prime table/readout controls `fieldWeight K` strongly enough to obtain
`FieldFourth K (exponent j)`.

The needed bridge is therefore not just a scalar identity. It must include:

1. a uniform assignment `(K,j) -> (Q,D)` to GIGA data;
2. a proved identification or domination of the GIGA prime readout by
   `fieldWeight K` on all sufficiently large fourth-power cutoffs;
3. the correct main term `N/2` and error `C*N^a`, with `a=1/2+1/j`;
4. constants and thresholds allowed to depend on K and j, but a successful
   unbounded set of tower stages.

An upper bound on `log residual` is insufficient by itself: the Riesz
receiver needs a lower bound for the actual field-weighted sum.

## Formal attachment change

`SixLinkAttachment.lean` now asks for the exact
`O02Riesz.FieldLevels T` bridge from CX_GIGA_GP, then applies
`O02_of_field_riesz` and `galois_grh_of_O02`. This is a more precise
interface than directly requesting `CX_PNT_SPLIT_FOURTH T`.

The field `fieldFourth` remains an explicit open construction obligation.
It is not proved by the existing GIGA certificate.

## Status

- Existing receiver equivalence: available in source.
- O01 field background: standard input, constructible by ordinary
  completion and Aramata–Brauer theory.
- GIGA fixed-scalar endpoint: r5 native build receipt recorded separately.
- GIGA-to-FieldFourth map: WX/O02 open.
- O03-O06 shared automorphic readout: open.
- No CX-only URH theorem established.
- No new Lean build submitted.