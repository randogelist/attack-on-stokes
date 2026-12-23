# PreLean pass 5 — exact status of the six-link GIGA attachment

## What is now formalized

`GIGAFourthBridge.lean` defines `GIGAFieldEncoding Wstar T` and proves
`splitFourth_of_CX_and_encoding`. Its fields identify a cofinal set of
tower levels with GIGA `Parameters`/`Data` and ask the native certificate
to transfer to the exact `FourthAt (T.stage j).K (exponent j)` predicate.

`SixLinkAttachment.lean` then reuses:
- `FieldBackground.onTower` for O01;
- `FieldBackground.continuations` for the O02 descent;
- `O02_of_field_riesz` / `galois_grh_of_O02` for O02;
- `O03_of_standard_products` for O03;
- `O04_of_gl1` and `O05_of_gl1` for O04/O05;
- `O06_of_automorphy` for O06;
- `URH_of_galois_grh_direct` for the final receiver.

## Critical logical accounting

The current theorem is NOT yet `CX_GIGA_GP -> URH` alone.
`GIGASixLinkAttachment` still contains:

1. `fieldEncoding : GIGAFieldEncoding Wstar T`, whose
   `primeRowTransfer` is exactly the missing GIGA-to-Dedekind-Riesz proof;
2. `upper : GIGAUpperFourLinks Wstar`, whose fields include
   `grandRH : CX_GIGA_GP Wstar -> GRAND_RH_on U`, plus Grand products,
   two GL(1) value identifications and a normalized motivic product identity;
3. `fieldBackground`, the ordinary number-field completion and
   Aramata–Brauer infrastructure needed for O01 and Galois continuations.

The first two are not derived by the current native GIGA certificate.
Writing them as fields of a structure makes the composition explicit but
does not prove them from CX.

## Why the GIGA estimates do not yet imply O02

The GIGA endpoint controls a Selmer-style `Data D` prime table through
`gpIndex`, `gpProjection`, `gpLoose_sum`, `gp_table_exists` and
`gp_index_only`. The O02 target is a lower bound for the actual Dedekind
field row:

    (m^4 : ℝ) / 2 - C * (m^4 : ℝ)^exponent
      ≤ riesz (fieldWeight K) (m^4)

for cofinally many Galois tower stages.

An upper bound on a residual denominator, even exact residual saturation
for its own algebraic scalar, is not a lower bound on this field-weighted
Riesz sum. The missing proof must construct the map from `(K,j)` to
`(Q,D,Wstar)` and prove a prime-row domination with the correct main term
`1/2`, exponent, and cofinal quantifiers.

## Why O03-O06 do not yet follow

- `GRAND_RH_on U` is itself an RH statement for all standard automorphic
  L-functions in U. It cannot be treated as ordinary bookkeeping.
- `ResidualProducts` must identify every residual Grand label with a fixed
  finite product of completed standard factors or a valid one-way cover.
- O04 and O05 require separate value-level GL(1) models for the general
  and finite-order Hecke remainders.
- O06 requires the correctly directed normalized product identity
  `product standardL = q * motivic value` with q holomorphic on the strip.

None of these arithmetic identifications is supplied by the existence of
a GIGA native certificate alone.

## Shortest honest next route

1. First derive `primeRowTransfer` from existing GIGA prime-root estimates.
   Do not weaken it to a generic upper residual estimate.
2. In parallel, identify the exact standard-L family represented by the
   fixed scalar `Wstar`; test whether one construction yields both
   `GRAND_RH_on U` and `ResidualProducts`.
3. Reuse the already available GL(1) and motivic receiver theorems only
   after their value identities are established.
4. Construct the standard `FieldBackground` separately from ordinary
   completion and Aramata–Brauer theory.

## Evidence status

- Source interfaces inspected and published/read back.
- Existing O02 receiver and six-link assembly are reusable.
- GIGA fixed-scalar E01 r5 native build receipt is separate evidence.
- `GIGAFourthBridge.primeRowTransfer`: WX, not proved from CX.
- `GIGAUpperFourLinks.grandRH` and arithmetic identifications: WX.
- No new Lean build for the attachment package.
- No CX-only URH theorem, no conditional-formal-closure, and no closure claim.