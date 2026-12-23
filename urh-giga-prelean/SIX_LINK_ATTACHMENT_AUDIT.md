# Six-link GIGA attachment audit

Target: `CX_GIGA_GP Wstar -> UNIVERSAL_RH selectedUniversal`.
Base source: `6d3c96ae5663303206d3aaa09cbb5acbc99eef47`.
Mode: PreLean. No closure claim.

## Exact receiver

`Secondgen.Admission.OddURH.O02Riesz.URH_of_galois_grh_direct` consumes:

1. O01: `TowerBackground T`;
2. O02: `GALOIS_DEDEKIND_RH`;
3. O03: `GrandData selectedFamilies.grand`;
4. O04: `Sector selectedFamilies.hecke selectedFamilies.grand`;
5. O05: `Sector selectedFamilies.finiteHecke selectedFamilies.grand`;
6. O06: `Sector selectedFamilies.motivic selectedFamilies.grand`.

Its conclusion is exactly `UNIVERSAL_RH selectedUniversal`.

## Attachment compression

O03-O06 should not be built as four independent bridges. Existing endpoints
give the following common-universe construction:

- One `AutomorphicUniverse U`;
- `GRAND_RH_on U`;
- `ResidualProducts selectedFamilies.grand U`;
- `GL1Model selectedFamilies.hecke U`;
- `GL1Model selectedFamilies.finiteHecke U`;
- a normalized motivic family `M`;
- `Identifies selectedFamilies.motivic M`;
- `StandardProducts M U`.

Then existing theorems produce:

- O03 via `O03_of_standard_products`;
- O04 via `O04_of_gl1` and `gl1_of_grand`;
- O05 via `O05_of_gl1` and the same `gl1_of_grand`;
- O06 via `O06_of_automorphy` and the same `GRAND_RH_on U`.

Thus the upper four links share one Grand-RH input and four arithmetic
identification/product data. This is the shortest reusable upper attachment
found in the existing source.

## Six-link attachment contract

`URHGIGAPreLean/SixLinkAttachment.lean` defines:

- `GIGAUpperFourLinks Wstar`: the common-universe arithmetic realization;
- `GIGASixLinkAttachment Wstar`: O01 derived from one standard `FieldBackground` via `onTower`, O02 through `GIGAFieldEncoding Wstar T`, whose cofinal prime-row transfer
  derives the split-fourth estimate from the native GIGA certificate, and the
  shared upper-four package;
- `upper_four_links_of_CX`: constructs O03-O06 using the existing endpoints;
- `selected_URH_of_CX_GIGA_GP_six_links`: applies the frozen direct receiver.

The only conjectural premise in the final theorem is `CX_GIGA_GP Wstar`.
The structure is a construction contract, not evidence that its fields
have already been derived from CX. The redundant independent O01 and
Galois-continuation fields have been removed: one `FieldBackground`
constructs both.

## Link-by-link evidence and missing derivation

| Link | Existing endpoint | What GIGA attachment must construct |
|---|---|---|
| O01 | `FieldBackground.onTower`, `O01_of_aramata` | A cofinal tower plus ordinary completion and Aramata–Brauer field background. The same background also supplies Galois continuations. |
| O02 | `galois_grh_of_O02` | Construct `GIGAFieldEncoding Wstar T`: cofinal admissible stages and the exact native-certificate-to-`FourthAt` Riesz transfer; then reuse the existing theorem with `GaloisContinuations` and O01. This is the principal RH-bearing bridge. |
| O03 | `O03_of_standard_products` | Residual standard-factor product for each non-character Grand label, plus the shared Grand-RH input. |
| O04 | `O04_of_gl1` | Value-level GL(1) identification of the remaining general Hecke labels. |
| O05 | `O05_of_gl1` or `O05_of_class_field` | Separate finite-order GL(1) identification or class-field product. |
| O06 | `O06_of_automorphy` | Normalized motivic identification and standard-product identity, using the same Grand-RH input. |

## Critical logical guard

`GALOIS_DEDEKIND_RH` is not a harmless helper: it is a full RH statement
for every finite Galois number field. The revised contract does not assume
it directly: it asks GIGA to produce `O02Riesz.FieldLevels T` (equivalent to `CX_PNT_SPLIT_FOURTH T`) and reuses
`galois_grh_of_O02` with O01 and Galois continuations. `GRAND_RH_on U` is
also an RH statement for the selected automorphic universe and must itself
be derived from CX_GIGA_GP, not imported as an unproved field.

The GIGA endpoint presently proves a fixed-scalar algebraic certificate
and exact denominator saturation. No inspected endpoint maps that
certificate to the field's split-prime Riesz row, Galois Dedekind zero
locations, Grand standard-L zeros, the selected Hecke labels, or the
normalized motivic family. The new `GIGAFieldEncoding` names the first
missing transfer precisely; it does not prove it.

Therefore the current formal attachment is a reusable conditional
composition with explicit open construction fields. It is not yet a proof
that CX_GIGA_GP constructs O01-O06.

## Recommended derivation order

1. O02 first: construct the `GIGAFieldEncoding` cofinal index map and prove
   its prime-row/Riesz transfer to `FourthAt`. Then reuse
   `galois_grh_of_O02`. Note that `CX_PNT_SPLIT_FOURTH T` is equivalent to
   Galois Dedekind RH once O01 and Galois continuations are available, so
   this is the principal RH-bearing mathematical obligation, not a routine
   prime-count lemma.
2. O03 and the shared `GRAND_RH_on U`: identify the exact standard-L
   readout generated by the same prescribed GIGA scalar.
3. O04/O05: reuse the same universe's degree-one restriction, keeping
   general and finite-order remainder identifications separate.
4. O06: use the same universe and prove the normalized product identity.
5. O01: close the ordinary tower/relative-factor construction independently
   using the existing Aramata–Brauer route.

Do not promote a link based on a matching name, a native build of another
endpoint, or an assumed field in the attachment structure.

## Evidence

- Six-link receiver and source dependencies inspected at the pinned base.
- `SixLinkAttachment.lean` published and imported by `Main.lean`.
- No new Lean build submitted or observed.
- No O01-O06 bridge has been promoted to BX.
- No CX-only URH implication is established.

## O02 pre-lean refinement

The raw `splitFourth` field has been replaced in `SixLinkAttachment.lean` by
`fieldEncoding : GIGAFieldEncoding Wstar T`. The new module
`GIGAFourthBridge.lean` proves the composition from CX and that encoding to
`CX_PNT_SPLIT_FOURTH T`, then reuses `galois_grh_of_O02`. The remaining
sub-obligations are cofinal field encoding and prime-row/Riesz transfer.
Neither is currently proved from GIGA.

## New GIGA quadratic/cyclotomic field identification

Source inspection of the original `New.Data` modules found a concrete
candidate field map for O02. The GIGA parameter field is the quadratic
field K = Q(sqrt(-d)); `Data.nonsplitPrimes` is defined by the condition
`chiK P.d p != 1`. The E01 denominator index set is exactly
`insert D.N D.nonsplitPrimes`, and its index exponent vanishes off this set.

The associated field is `E = K(zeta_{N1})`. The source defines
`M_omega = (N0*d)^(s+6)` and proves `N1*d | M_omega`. Every prime supplied
by `Data.exists_prime_window` satisfies `p = 1 mod M_omega^2`, hence
`p = 1 mod N1*d`; away from the conductor this forces complete splitting
in E. This is a concrete route for identifying the selected GIGA prime
windows with split primes of the quadratic/cyclotomic field E.

Limitation: this identifies the window witnesses, not the full O02
Riesz mass. `FourthAt` requires a weighted split-prime sum of order N/2;
one prime in each log-window of width sqrt(logB) does not by itself give
that lower bound. Also, a family of such E fields must still be shown
cofinal in the O02 tower of arbitrary finite Galois fields.

The O02 register therefore remains at two WX endpoints:
1. compatible cofinal field/tower encoding;
2. full completely-split-prime Riesz mass transfer.
## Revision 12: O02 bypass through GrandDirect

Source inspection found a shorter existing receiver in
`URHGrandDirect/Spine/Arithmetic.lean` and `FieldsHecke.lean`:

- `literal_of_trivial`: `GL1Model trivialHeckeSector U` plus
  `GRAND_RH_on U` yields the represented Dedekind zero law;
- `fields_of_values`: `FieldValues U` constructs the trivial GL(1) model;
- `all_fields_of_values`: `FieldValues U` plus Grand RH yields all-field
  Dedekind RH;
- `URH_of_grand_direct`: one `Realization`, motivic identification,
  `GRAND_RH_on U` and normalized `StandardProducts` yield universal RH.

Therefore the O01/O02 analytic zero-location role can be bypassed as a
separate root input on the GrandDirect route. This is not a derivation of
O01/O02 as standalone roots; it is a shorter final receiver.

The new `GIGAGrandDirectBridge.lean` packages this route with explicit
CX-dependent suppliers. It still requires `GRAND_RH_on U`, `FieldValues U`,
GrandMatch, Hecke/finite-Hecke models, motivic identification and
StandardProducts. These are construction obligations, not established
consequences of CX_GIGA_GP.

### Correction to the GIGA E_s tower proposal

The GIGA field `E_s = Q(sqrt(-d))(zeta_{N1})` is abelian Galois over Q.
The O02 `Tower` definition requires `occurs` for every number field K:
some stage must admit a Q-algebra embedding K -> T.stage j. A tower whose
stages are only these abelian E_s cannot satisfy this for nonabelian
Galois number fields: a Galois subfield of an abelian extension is
abelian. Thus the E_s sequence cannot itself instantiate the universal
O02 tower. Its selected congruence primes do split in E_s, but that does
not transfer to arbitrary larger tower stages.

Accordingly, the previous O02 WX01 field-tower proposal is withdrawn as
a direct identification. The O02 split-fourth route remains optional only
if an independent universal tower and full split-prime Riesz transfer are
constructed.

### Active direct-route WX register

WX01: derive `GRAND_RH_on U` from the fixed-scalar GIGA certificate.
WX02: derive `FieldValues U` and the common Grand/Hecke/finite-Hecke
  realization for the actual family labels.
WX03: derive normalized motivic identification and `StandardProducts`.
WX04: eliminate `RHAX00_FAMILY_DATA` or reconstruct the exact selected
  family without it.

Remaining WX endpoints for the direct GrandDirect route: 4.
## Revision 13: finite-prime-Laguerre arithmetic route

The previous GrandDirect bridge exposed `GRAND_RH_on U` as a supplier.
The source `GrandRHArithmeticSkeleton` shows a sharper existing route:

`GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL A U coverage analytic hFinite`
derives `GRAND_RH_on U` from `FiniteArithmeticBound A`, where
`FiniteArithmeticBound A := ∀ D, Subexponential (finitePrimeLaguerre A D)`.

`finitePrimeLaguerre` is the actual finite sum of the pole Taylor
coefficient minus the von-Mangoldt/Laguerre sum through
`floor(exp(4*k))`. This gives the GIGA project a concrete arithmetic
target rather than the RH-strength supplier `GRAND_RH_on U`.

`GIGAFiniteLaguerreBridge.lean` packages this chain and calls the existing
GrandDirect receiver. The remaining central task is to transfer the
prescribed-scalar GIGA prime table and local norm bounds to this exact
finite Laguerre sum with matching coefficients, cutoff and normalization.

Remaining WX endpoints for the finite-Laguerre route: 4.