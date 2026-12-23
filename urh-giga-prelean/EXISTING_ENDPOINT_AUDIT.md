# Existing Lean endpoint audit: CX_GIGA_GP → selected URH

Branch: main
Mode: PreLean
Target: UNIVERSAL_RH selectedUniversal under CX_GIGA_GP only

## Findings

The repository already contains several reusable endpoints. They should be
imported rather than recreated.

### A. GIGA arithmetic backend

1. `RHRed.GIGAGP_E01.CX_GIGA_GP`
   - `FixedScalarGIGAAdmission`
   - `NativeGIGACertificate`
   - `cx_giga_gp_nativeCertificate`
   - fixed scalar is preserved; no existential witness substitution.
2. `RHRed.GIGAGP_E01.Spine.Fixed.gp_fixed_iff`
   - fixed-row/fixed-scalar admission iff the complete native certificate.
3. `RHRed.GIGAGP.Spine.Arithmetic.gp_norm_local`
   - local scalar norm bound gives a bound on denominator valuation at
     deficient primes.
4. `RHRed.GIGAGP.Spine.Arithmetic.gp_exact`
   - local estimates plus the prime table establish `GIGA_GP b κ`.
5. `RHRed.GIGAGP.Spine.Arithmetic.gp_index_only`
   - strongest immediate transfer endpoint:
     `log (residual b κ) / card(s) ≤ ∑_{p in deficit} gpProjection D p`.
6. `gp_rows_bound`, `gp_table_exists`, and
   `RHRed.GIGAGP.Spine.TableProduct.factorization_C`
   - uniform table construction, row cost, and exact prime-exponent identity.

### B. M_URH finite receiver

1. `MURHEquivalence.spec_nonhalt_iff`:
   `SpecNonhalt h L ↔ AllPass h L`.
2. `MURHEquivalence.all_pass_iff_rows`:
   `AllPass h L ↔ (∀ j, 1 ≤ j → line j)`, given row calibration.
3. `MURHEquivalence.URH_OF_FINITE_EXISTENCE`:
   finite negative-score witness plus a `WitnessBackend` yields target `U`.

Critical limitation: `WitnessBackend.sound` itself assumes that every
admissible negative-score witness implies `AllPass`. It is not a theorem
deriving soundness from GIGA. Likewise, a negative-score witness is an
existence input, not a consequence of the GIGA certificate as currently
connected. Thus this receiver does not close the GIGA bridge by itself.

### C. Direct selectedUniversal receiver

1. `Secondgen.Admission.OddURH.selected_urh_of_odd_primes`
   - concludes exactly `UNIVERSAL_RH selectedUniversal`.
   - requires `DownwardProviders selectedFamilies`, Grand and motivic
     `OddReconstruction` data, and prime bounds for both sectors.
2. `selected_urh_of_factors`
   - alternative using two factorization bounds and the same downward
     providers.
3. `selected_urh_of_ahvrpnt`
   - uses an explicit AHVRPNT family extension and motivic cover; this is
     not suitable if CX_GIGA_GP must be the sole nonstandard assumption.
4. `OddReconstruction.iff_prime`
   - converts each sector's zero-line law to its prime-statistic bound.

Critical limitation: GIGA currently has no map to the `GlobalPLSIAdapter`,
`ResolventDecomposition`, or prime-statistic objects required by
`OddReconstruction`. The bridge from GIGA residual projection mass to
these prime bounds remains to be derived.

### D. Alternative URHStrong receiver

1. `URHStrong.pass_from_late`
   - `PartA` plus `SmallCertificates` gives `SmallPass`.
2. `URHStrong.stage02_of_inputs`
   - `Realization`, `SmallCertificates`, and `DigitTransfer` give PartB.
3. `URHStrong.stage03_of_exclusion`
   - `RowExclusion` gives the URH conclusion.
4. `URHStrong.urh_of_inputs`
   - composes the three stages.

Critical limitation: PartA, realization, certificate lateness, digit transfer,
and row exclusion remain explicit. This is not a shorter attachment unless
GIGA can be shown to supply the late certificate estimates and the remaining
analytic row data.

## Recommended shortest route

Do not build another finite-stage receiver. First try to prove a single
bridge lemma from the GIGA residual estimate to the exact M_URH provider
statistic:

```lean
GIGAResidualBound ... → MURHEquivalence.Pass h L j k
```

uniformly in `j,k`.

If this is available, reuse `spec_nonhalt_iff` and the existing row
calibration endpoint. If not, compare the direct prime route:

```lean
GIGAResidualBound ... → PrimeBound D primeStatistic
```

for both Grand and motivic sectors, then apply
`selected_urh_of_odd_primes`.

The direct prime route is preferable if the GIGA projection term can be
identified with the AHVRPNT prime statistic without importing
`AHVRPNT_UNCONDITIONAL` as an extra assumption.

## Circularity guard

The current PreLean scaffold's `SelectedReceiverSoundness` is an explicit
equivalence between a chosen row proposition and URH. It is not a proof of
that equivalence. Do not count it as a bridge closed or as evidence that
CX_GIGA_GP implies URH.

Similarly, do not treat `WitnessBackend.sound` or
`finiteWitness_of_admission` as already proved by the existence of
`cx_giga_gp_nativeCertificate`.

## Evidence

- GIGA r5: native build pass for
  `+RHRed.GIGAGP_E01.CX_GIGA_GP:leanArts`.
- All other endpoints above are existing source interfaces; their use in
  this proposed attachment is not a new build or a new proof.
- No CX-only URH theorem has been established.
