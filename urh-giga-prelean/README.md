# CX_GIGA_GP → selected Universal RH: PreLean register

Branch: main
Target: URH under CX_GIGA_GP
Mode: PreLean
Toolchain: Lean 4.33.0

## Goal

```lean
GPArithmetic.CX_GIGA_GP Wstar →
  TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal
```

CX_GIGA_GP is the only intended conjectural premise. RH, GRH, Grand RH,
Universal RH, and any additional CX endpoint are not permitted as premises.

## Existing compiled/native input

- GIGA fixed-scalar admission: `RHRed.GIGAGP_E01.CX_GIGA_GP`
- Native fixed-row equivalence: `GPArithmetic.gp_fixed_iff`
- Native certificate extractor:
  `GPArithmetic.cx_giga_gp_nativeCertificate`
- M_URH receiver:
  `MURHEquivalence.URH_OF_FINITE_EXISTENCE`
- Exact target family:
  `TheEndOfRH.RHAxioms.selectedUniversal`

The GIGA r5 worker build passed. That is a native build receipt, not final
mathematical certification.

## Prepared package

- `lakefile.toml`: isolated package depending on rh-red and OZDI_asym.
- `lean-toolchain`: pinned to Lean 4.33.0.
- `URHGIGAPreLean/Audit.lean`: explicit bridge obligations and composition.
- `URHGIGAPreLean/GIGAZeroDefect.lean`: extracts exact residual denominator one and algebraicity from the fixed-scalar native GIGA certificate.
- `URHGIGAPreLean/MURHDirectReceiver.lean`: proves the exact integrated-potential-to-AllPass/SpecNonhalt receiver implication.
- `URHGIGAPreLean/ActualGIGAFitAdapter.lean`: now obtains the denominator, exponent table, embeddings and norm relation directly from `NativeGIGAData` extracted from the same fixed-scalar CX certificate; duplicate `b/κ/s/σ` and fit-table saturation fields have been removed.
- `URHGIGAPreLean/GIGAFourthBridge.lean`: original direct split-fourth bridge interface, retained for comparison.
- `URHGIGAPreLean/GIGAFieldFourthBridge.lean`: refined O02 interface targeting the full Dedekind logarithmic Euler row `FieldFourth`, then reusing `fourth_of_fieldFourth` to recover `FourthAt`.
- `PRELEAN_PASS13_O02_FIELD_ROW_COMPOSITUM.md`: common-compositum cofinal tower and exact Frobenius-order/prime-power analysis.
- `PRELEAN_PASS14_QUADRATIC_EULER_READOUT.md`: exact `lambdaClass = Λ(1-χ_d)` quadratic-character interpretation of the GIGA `primeSum`.
- `PRELEAN_PASS15_GIGA_QUADRATIC_READOUT.md`: connects `gpJet-dirCost`, `forcedPart`, `primeSum_eq_sum_localAsk`, and `gp_forced_arch` into the actual quadratic anti-invariant prime-power readout.
- `PRELEAN_PASS16_RIESZ_KERNEL_AUDIT.md`: identifies the exact `primeSum` kernel as a Riesz mean of `A_d(n)/n`, derives its two finite differences, and records why a one-sided bound does not imply the O02 Riesz lower bound.
- `PRELEAN_PASS17_PRIME_ERROR_REUSE.md`: reuses `RHRed.Radial.primeError_eq_sum` and `RadialOrbit.remainder_eq` as the exact compact transform.
- `PRELEAN_PASS18_A08_A09_QUADRATIC_SCOPE.md`: existing `AHVRQuick.A08/A09` supply the quadratic primeError estimate independently of CX; this does not cover nonabelian fields.
- `PRELEAN_PASS19_CYCLIC_RELATIVE_PRD.md`: reduces all-Galois O02 on paper to cyclic prime-degree relative zero exclusion and the exact fourth-power negative-deficit estimate BX-64.
- `PRELEAN_PASS20_ODD_CYCLIC_CHARACTER_OBSTRUCTION.md`: expands the exact Kummer polynomial discrepancy into order-ell characters and proves the abstract odd-prime limitation of quadratic readout.
- `PRELEAN_PASS21_EXPLICIT_KUMMER_SUPPORT_TEST.md`: gives an explicit irreducible pair `f=X²+d`, `g=X^(2ell)+d` whose discrepancy is supported exactly where the same-discriminant quadratic GIGA coefficient vanishes.
- `URHGIGAPreLean/O02DirichletReuse.lean`: reuses the compact prime-error theorem to obtain the all-character Dirichlet zero-line endpoint; this does not prove nonabelian Galois Dedekind RH.
- `URHGIGAPreLean/OnePrimeDenominatorTransfer.lean`: formalizes the finite max-ratio lemma as a weaker alternative when only one local quotient estimate is available.
- `URHGIGAPreLean/SelectedWindowZeroDefect.lean`: extracts exact residual one and removes the selected-window logarithmic defect term directly from the fixed-scalar CX certificate.
- `PRELEAN_PASS11_DIRECT_ZERO_DEFECT.md`: explains why the coefficient prime `p_*` is unnecessary under exact same-scalar GIGA saturation.
- `PRELEAN_PASS12_COMMON_GPFIT_WITNESS.md`: records the shared GPFit/IsFitFamily witness construction and exact projection identity.
- `PRELEAN_PASS10_FIXED_SCALAR_ONE_PRIME.md`: corrects the distinction between assuming fixed-scalar CX and deriving it from the existential E01 construction.
- `URHGIGAPreLean/GIGAGrandDirectBridge.lean`: alternate direct Grand receiver that exposes the automorphic supplier package.
- `URHGIGAPreLean/GIGAFiniteLaguerreBridge.lean`: preferred direct route through the finite prime-Laguerre arithmetic bound.
- `PRELEAN_PASS8_FINITE_LAGUERRE_ROUTE.md`: exact finite-Laguerre statistic and GIGA comparison obligation.
- `PRELEAN_PASS9_MOVING_SCALE_LAGUERRE.md`: uses the existing `exists_data` construction and universal CX quantifier to cover each finite Laguerre cutoff; isolates coefficient identity and pole remainder as the true remaining bridge.
- `PRELEAN_PASS7_O02_DIRICHLET_REUSE.md`: records the exact abelian/all-field boundary.
- `O02_DATA_FIELD_REALIZATION_AUDIT.md`: documents why the GIGA cyclotomic CM fields are not automatically the arbitrary finite Galois fields in O02.
- `DAI/GIGA_TO_SPLIT_FOURTH_B-TIER.txt`: active two-WX derivation register for that bridge.
- `URHGIGAPreLean/Main.lean`: package entry point.
- `MURH_ATTACHMENT_AUDIT.md`: exact frozen receiver and unresolved attachment obligations.

## Cross-inferred receiver structure

The existing M_URH source proves:

```lean
SpecNonhalt h L ↔ AllPass h L
AllPass h L ↔ (∀ j, 1 ≤ j → line j)
SpecNonhalt h L ↔ U
```

The first equivalence is definitional finite-stage combinatorics. The second
uses a row calibration. The final target requires the actual selected-family
row characterization; it cannot be replaced by a generic Coverage
structure without proving that coverage for the frozen selectedUniversal.

## Exact arithmetic consequence already available

The native certificate contains `GIGA_GP b κ`. Existing endpoints
`GIGA_GP_iff` and `GIGA_GP_iff_residual_eq_one` therefore give
`residual b κ = 1` exactly, and `b.factorization p ≤ κ p` for every prime.
The new `GIGAZeroDefect.lean` exposes this consequence for the prescribed
scalar supplied by CX_GIGA_GP.

This removes residual denominator deficiency at the certificate level. It
does not yet identify the zero-defect statement with an M_URH digit score or
a PLSI prime statistic; those receiver maps remain open.

## M_URH direct receiver reduction

The frozen provider is `ℕ → ℕ → ℤ`; its `signedPrefix`, `digit`,
`cubicSum`, `Pass`, `AllPass` and `SpecNonhalt` definitions are reused.
`MURHDirectReceiver.lean` formalizes the direct implication from the
uniform integrated bound `T_j(k²) ≤ 200*k³` to `AllPass` and `SpecNonhalt`.
This is the receiver-side BX109 reduction only; it does not prove the
uniform bound from GIGA.

The actual GIGA RH receiver `fit_deficiency_bound` additionally requires
an `IsFitFamily`, the same inverseProduct data, auxiliary polynomial P,
finite-place bounds and deficient-prime row comparison. The E01 native
certificate does not automatically supply these objects.

**Fixed-scalar gate:** `NativeGIGACertificate` contains `IsAlgebraic ℚ W`,
so CX_GIGA_GP forces the prescribed `Wstar` to be algebraic. The proposed
`Wstar = A0 * Zplus` must meet this requirement. Its exact source
identification is still open.

## Exact fit adapter

`ActualGIGAFitAdapter.lean` mirrors the actual arguments of
`GPArithmetic.fit_deficiency_bound`: fit family, ramified-use data, lift
set, projection budget, conjugate product, reduced denominator/table,
auxiliary polynomial, archimedean and finite-place bounds, and the same
scalar's deficient-prime row comparison. Its theorem reuses the existing
GIGA deficiency result rather than reproving it.

The adapter explicitly records `W = Wstar Q D`. This prevents silently
replacing the fixed scalar with the separate M_URH dyadic encoding. Its
`IntegratedPotentialControlled` predicate is still an open comparison; the
adapter does not prove it from the residual estimate.

## Direct Grand / finite-Laguerre alternative

The package now also exposes a direct receiver that bypasses O01/O02:
`FiniteArithmeticBound A -> GRAND_RH_on U -> UNIVERSAL_RH selectedUniversal`.
The exact statistic is `finitePrimeLaguerre A D k`, and the required bound is
subexponential in k for every automorphic datum D. This is a shorter receiver
chain than the six-link tower, but GIGA must still be shown to control the
actual von Mangoldt/Laguerre coefficients and pole Taylor term for every
D. Its prime table is not automatically that statistic. See
`PRELEAN_PASS8_FINITE_LAGUERRE_ROUTE.md`.

## Six-link URH attachment

`SixLinkAttachment.lean` uses the exact receiver
`URH_of_galois_grh_direct`. It derives O01 and Galois continuations from one
standard `FieldBackground` using `FieldBackground.onTower` and
`FieldBackground.continuations`. It reduces O02 to the exact obligation
`CX_GIGA_GP -> O02Riesz.FieldLevels T`, then reuses
`O02_of_field_riesz` and `galois_grh_of_O02`. `FieldLevels` is equivalent
to the cofinal fourth-power Riesz estimate for the actual Dedekind
`fieldWeight`.
O03-O06 are compressed into one shared automorphic universe: residual Grand
products, two GL(1) identifications, and a normalized motivic standard-product
identity, all with one common `GRAND_RH_on U` consequence from CX.

This removes a duplicated O01/continuation input. A cofinal Galois tower and
the standard field background are still required. Also note that the existing
`grh_iff_continuations_and_cofinal` theorem identifies the cofinal fourth-power
condition with Galois Dedekind RH once the background is supplied: O02 is the
main RH-bearing implication to prove, not a routine consequence of a local
certificate.

The refined `GIGAFieldFourthEncoding` requires the same explicit field embedding but targets `FieldFourth` rather than `FourthAt`. The existing theorem `fourth_iff_fieldFourth` justifies this receiver reduction for exponents above 1/2. A more concrete quadratic subroute is now identified: the GIGA archimedean scalar `gpPplus` encodes `gpJet-dirCost`, which is exactly the sum of the quadratic anti-invariant `primeSum` readout over places. See pass 15. The partial-summation/Riesz transfer and the nonabelian generalization remain open. Pass 16 corrects the kernel mismatch; pass 17 then finds the existing exact `primeError` transform and orbit/remainder identity, so a new partial-summation proof is unnecessary. The quadratic primeError remainder bound is already supplied by A08/A09. Do not duplicate it with a reverse CX archimedean estimate. The outstanding O02 problem is the BX-64 negative fourth-power deficit estimate for each fixed `(T,ell)`. Pass 20 makes the exact mismatch explicit: the polynomial discrepancy is an order-ell Kummer-character packet, while current GIGA supplies one quadratic character. For odd ell, every quadratic character restricts trivially to C_ell. A valid attachment therefore needs a generalized class-character/Kummer readout or a new identity deriving that packet from the fixed-scalar CX.

The current `GIGAFieldEncoding` now explicitly requires `stageFieldEmbedding`:
`(dataAt j).E →ₐ[ℚ] (T.stage j).K`. This prevents the prime-row transfer
from silently treating an unrelated GIGA datum as the O02 field. The
embedding itself still has to be constructed on a cofinal set of stages.
See `O02_DATA_FIELD_REALIZATION_AUDIT.md`.

This is an attachment contract, not a proof of those fields. In particular,
`GRAND_RH_on U` and `CX_PNT_SPLIT_FOURTH T` are RH-bearing outputs and must be
derived from CX_GIGA_GP. The arithmetic identifications and O01 tower
construction must also be supplied. The O02 bridge must identify the GIGA
prime readout with the actual Dedekind field-weighted Riesz sum; an upper
bound on the GIGA residual alone does not provide the required lower bound. See `SIX_LINK_ATTACHMENT_AUDIT.md`.

## Three explicit bridge obligations

1. **Finite extraction.**
   From CX_GIGA_GP derive an admissible witness with negative score:
   `GIGAFiniteExtraction`. This is the main arithmetic obligation.
2. **Certificate soundness.**
   The native GIGA certificate for the exact `Wstar(Q,D)` and the exact
   witness Data must imply `AllPass`: `GIGACertificateSoundness`.
3. **Selected receiver.**
   Derive the row predicate from the actual selectedUniversal family:
   `SelectedReceiverSoundness`. It must not be assumed through an abstract
   equivalence whose content is already URH.

The analytical scalar itself remains open: `Wstar` must be identified with
the authenticated, normalized `A0 * Zplus` from the analytical construction.

## Important correction

The earlier Main scaffold used a generic `Coverage` field. That field
encodes both directions of the desired target equivalence and is therefore
not a derivation from GIGA. The revised Audit module instead exposes the
actual row predicate and the exact selected-family characterization as an
explicit open theorem obligation.

## Formal status

This is PreLean preparation. The composition theorem is conditional on the
three bridge obligations being constructed. It does not claim that they
follow from CX_GIGA_GP yet.

No `axiom`, `sorry`, or hidden conjectural assumption has been added by
the PreLean scaffold. No Lean compilation of this new package has yet been
performed.

## Next work order

- Authenticate `Wstar = A0 * Zplus`.
- Derive finite negative-score witness extraction from the GIGA denominator
  and prime-exponent data.
- Derive certificate-to-AllPass soundness uniformly.
- Prove the row calibration and selectedUniversal characterization.
- Submit the package to the authorized native Leaner worker after these
  source preparations.


## O02 split-fourth pre-lean

`GIGAFourthBridge.lean` now removes the raw `CX_PNT_SPLIT_FOURTH` supplier
from the six-link contract. It replaces it with `GIGAFieldEncoding`, whose
cofinality and prime-row/Riesz transfer are the exact open obligations.
`splitFourth_of_CX_and_encoding` then obtains the O02 input from the
prescribed-scalar native certificate. This is a formal composition, not a
proof of the encoding fields. The B-Tier register is
`DAI/GIGA_TO_SPLIT_FOURTH_B-TIER.txt` (two WX endpoints).

## Revision 12: direct GrandDirect route

`URHGIGAPreLean/GIGAGrandDirectBridge.lean` now imports the existing
`URHGrandDirect` receiver. This is shorter than the O02 split-prime route:
`GrandDirect.literal_of_trivial` obtains represented Dedekind RH from the
trivial GL(1) model and `GRAND_RH_on U`; `URH_of_grand_direct` assembles
the selected family from a shared `Realization`, motivic identification,
Grand RH and normalized standard products.

The new `GIGAGrandDirectSuppliers` exposes the exact remaining construction
obligations: `FieldValues`, `GrandMatch`, general and finite Hecke models,
`GRAND_RH_on U`, motivic identification and `StandardProducts`.
`universal_of_CX_GIGA_GP_via_grand` is only the conditional composition
from those fields; it does not derive them from CX.

CORRECTION: the O02 `GIGAFieldEncoding`/split-fourth route is now optional
and not the preferred route. The GIGA cyclotomic fields `E = K(zeta_N1)`
are abelian over Q, whereas the O02 `Tower` must cover embeddings of every
number field, including nonabelian Galois fields. The E-sequence cannot
itself be that universal tower. The selected prime-window splitting fact
remains valid for E, but does not imply splitting in arbitrary larger
tower stages or the required Riesz mass.

`RHAX00_FAMILY_DATA` remains unresolved for the exact selected-family
specialization. The generic `canonicalFamily F` theorem is kept separate
from the selected theorem so this dependency is not hidden.
## Revision 13: expose the actual arithmetic input to Grand RH

`GIGAFiniteLaguerreBridge.lean` improves the direct route by removing
`GRAND_RH_on U` as a supplier field. It uses the existing
`GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL` theorem, whose explicit arithmetic
input is `FiniteArithmeticBound A` (subexponential growth of the actual
finite prime-Laguerre sums at cutoff `floor(exp(4*k))`).

The new `GIGAFiniteLaguerreSuppliers` record keeps the analytic
`ForwardConditions`, exact automorphic coverage, selected-family
realization, and motivic products visible, while the central new
CX-dependent target is now `FiniteArithmeticBound A`.

This is a sharper target than assuming Grand RH, but it remains open.
The exact coefficient, Laguerre weight, cutoff, pole Taylor normalization
and prescribed GIGA scalar must all be matched.
## Revision 14: Taylor-cancellation reduction

`PRELEAN_PASS9_TAYLOR_CANCELLATION.md` records the exact source-level
equivalence between the finite prime-Laguerre statistic and the Taylor
coefficient subexponential bound, using the existing Euler/Taylor identity
and omitted-tail results. The absolute Laguerre envelope is only O(5^k)
and does not close the required every-base subexponential estimate.

The true GIGA bridge must identify the prescribed scalar/prime table with
the actual automorphic von-Mangoldt coefficients and pole Taylor term,
then prove cancellation for every covered automorphic datum. This remains
open; no WX endpoint is promoted.
## Revision 15: route priority correction

The direct M_URH fit route is now the preferred active derivation. It has
more source-level overlap with the actual GIGA certificate: exact scalar,
p-adic row bounds, rounded prime table, denominator saturation and the
existing `fit_deficiency_bound` theorem. The frozen M_URH receiver then
maps the integrated potential to AllPass/SpecNonhalt and the selected
target under explicit RowCalibration and Coverage.

The Grand finite-Laguerre route remains an alternate. Its all-automorphic
coefficient realization and Taylor cancellation are a wider bridge.

Active B-Tier register: `DAI/GIGA_GP_URH_B-TIER.txt` (three WX endpoints).
See `PRELEAN_PASS10_MURH_ROUTE_PRIORITY.md` and `PRELEAN_PASS12_COMMON_GPFIT_WITNESS.md`.
## Revision 16: GPFit supplies the exact local projection interface

`PRELEAN_PASS11_GPFIT_PROJECTION_BRIDGE.md` records a source-level
reduction: `Data.GPFit` supplies the two `DenominatorLe` estimates
required by `Data.IsFitFamily`. Enlarging the witness budget from
`gpRowBudget*log` to `gpLoose=rowBudget*log` is permitted by `gp_spare`,
and `gpLoose_sum` retains the B₀ total.

Because `LiftIndex=Icc 1 D.m`, choosing A=univ and
`d=rowDim*(r+k)` gives the exact identity
`projectionCost = gpProjection`. The common θ must still carry the
global `height_le` condition; separate existential witnesses are not
identified automatically. Correction: this matches only the exponential
cost; it does not prove the full `W_row`, which also contains the
`inverseProduct` norm factor.

The pass also recommends eliminating duplicate b/κ/table fields in
`ActualGIGAFitAdapter` by using the exact `NativeGIGAData` certificate
witness throughout.
## Revision 19: same-witness fit-family derivation and row-factor boundary

The new pass-13 derivation shows how GPFit supplies IsFitFamily on the
same twist: the local denominator estimates enlarge via gp_spare, the
global B0 budget follows from gpLoose_sum, and the ramified height follows
from the second prime-budget estimate plus HeightLe.of_le.

Correction to the projection-transfer conclusion: the native local
comparison proves the exponential projection cost, but the full
fit_deficiency_bound hypothesis W_row also contains the local norm of
inverseProduct. The projection identity alone does not establish that
factor. The empty-use specialization makes the factor 1 but can be
mathematically uninformative. The useful nonempty-use comparison and the
scalar-to-integrated-potential bridge remain open.

## Revision 20: explicit projection-cost repair

Pass 14 withdraws the claim that the Classical.choose denominator witness
inside projectionCost is automatically the explicit gpLoose budget.
The safer mathematical route is to use the generic deficiency_bound
directly with proj=gpProjection; gpLoose_sum controls its prime sum
without invoking the chosen IsFitFamily witness.

The remaining local comparison still requires the extra
norm(inverseProduct) factor. GPFit supplies upper bounds on inverse
ramified ratios, not this lower comparison. The finite one-prime lemma
does not construct its arithmetic maximizing prime. The scalar coupling
and M_URH integrated-potential transfer remain open.
## Revision 22: same-witness GPFit to IsFitFamily

`URHGIGAPreLean/GPFitToIntrinsicFit.lean` is indexed from Main. It
converts one `GPFit θ` into `IntrinsicFit θ` using the exact local
denominator tests, `gp_spare`/`gpLoose_sum` and the public copy of the
A01 finite inverse-ratio budget. `fit_iff_intrinsic` then yields
`IsFitFamily θ` for the same twist. No second existential witness is
combined.

The conversion does not prove the `Classical.choose` denominator witness
inside `projectionCost` equals the explicit GPFit budget; the old
projectionCost=gpProjection claim remains withdrawn.

Also, exact same-scalar CX saturation gives residual=1, so the
fit-deficiency residual bound alone cannot provide the M_URH signed
integrated-potential bound. The selected-window zero-defect route remains
separate and requires window existence and universal zero transport.
## Revision 23: derive adapter fit from GPFit

`ActualGIGAFitAdapter` now stores only `gpFit : D.GPFit θ`.
The redundant `fit : D.IsFitFamily θ` field is removed; the adapter
derives it through `gpFit_to_isFitFamily D B.gpFit` from the same
twist before applying `fit_deficiency_bound`.

This is a source-level dependency reduction, not a proof of the
integrated-potential estimate.
## Revision 24: inverseProduct local direction audit

The source audit confirms that `RamifiedUse` forms `inverseProduct` from
weighted inverse `Pair.ratio` values. `GPFit.inv` and the underlying
twist-existence theorem bound those inverse ratios from above. But the
fit-deficiency `W_row` requires a lower bound on the p-adic norm of the
whole inverse product, equivalently upper bounds on the original ratios.

The all-sign inverse-ratio estimate does not by itself reverse direction
at the same twist. `Pair.ratio_ne_zero_and_real` and `Pair.lValueProd_eq`
are reusable identities, but the latter leaves twisted/untwisted
L-value product terms uncontrolled. `HeightLe` for the p-indexed family
also does not supply a pointwise local lower bound.

Thus the nonempty-use hrow remains open. The next precise endpoint is a
local reciprocal-control lemma for the actual ramified-use list with
fixed sign, twist and embedding dependencies.

Evidence correction: the GPFit-to-IsFitFamily module and adapter
simplification are prepared source, not Lean-verified BX endpoints.
## Revision 25: direct/inverse envelope split

`GIGAOnePrimeEnvelopeBridge.lean` exposes the two existing E01
`GPEnvelope` estimates for `D.z(θ)/D.z(1)` and its reciprocal.
Together with `gp_forced`, they give the local quotient estimates
needed by the one-prime denominator argument, with total local exponent
controlled by `gp_absorb` and the exact native `gpTableCost`.

The candidate analytic split is `A0=gpPplus*Hdir`, `Zplus=Hinv`,
where Hdir/Hinv are the actual multipliers in the direct/inverse
envelopes. The fixed-scalar identity `Wstar=A0*Zplus` must be
authenticated for the same Data, twist family, row basis and
normalization. It is not inferred from notation.

If authenticated, the local quotient estimates hold for every
prime-place embedding, so the finite max-ratio selection is not needed
for this local part. The remaining tasks are the global cost sum and
the selected-window/M_URH transport. No compilation or proof promotion.
## Revision 26: paired envelopes supply both local quotient directions

Pass 19 distinguishes the earlier GPFit.inv-only limitation from the
stronger paired source results gp_direct and gp_inverse. These give
GPEnvelope bounds for the volume quotient and its reciprocal. Together
with gp_forced and gp_absorb, they derive both local quotient
inequalities and their combined native table cost at every prime-place
embedding, provided the actual analytic factors satisfy
A0=gpPplus*Hdir, Zplus=Hinv for the same envelope multipliers.

If authenticated, the local quotient estimates hold for every
prime-place embedding, so the finite max-ratio selection is not needed
for this local part. The remaining conversion from p-adic local norms
to the normalized denominator contribution, including all embeddings
above p, is still an explicit proof obligation. No compilation or proof
promotion.