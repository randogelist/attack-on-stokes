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

## Prepared files

- `lakefile.toml`: isolated package depending on rh-red and OZDI_asym.
- `lean-toolchain`: pinned to Lean 4.33.0.
- `URHGIGAPreLean/Main.lean`: explicit composition interface.

## Dependency spine

1. **Analytical scalar identification.** Fix the exact project scalar
   `Wstar(Q,D)`, intended to be the normalized `A0 * Zplus`. It must be
   defined independently of the certificate witnesses. This is not yet
   present in the GIGA E01 package and remains open.
2. **CX admission.** Apply the existing native extractor to the exact
   `Data(Q)` attached to each witness. No existential scalar substitution.
3. **Finite witness extraction.** Derive an admissible witness with negative
   score from CX_GIGA_GP. This is the central arithmetic bridge and remains
   open; it is represented by
   `GIGAURHBridge.finiteWitness_of_admission`.
4. **Certificate soundness.** Convert the native certificate for that same
   witness into all M_URH pass inequalities. This remains open and is
   represented by `GIGAURHBridge.nativeSound`.
5. **Receiver calibration and coverage.** Prove the existing M_URH row
   calibration and coverage statements for the frozen
   `selectedUniversal` family. These remain explicit fields:
   `rowCalibration` and `selectedCoverage`.

## Formal status

The prepared composition theorem is conditional on a constructed
`GIGAURHBridge Wstar`. It does not claim that this structure exists and
does not yet prove the requested CX-only implication.

No `axiom`, `sorry`, or hidden conjectural assumption has been added by
the PreLean scaffold. The unresolved fields are visible as construction
obligations.

## Next work order

- Recover the authenticated analytical definition of `Wstar = A0 * Zplus`.
- Identify the exact map from the GIGA Data family to the M_URH Provider,
  level, admissibility predicate and score.
- Derive finite witness extraction and native-certificate soundness on paper.
- Close row calibration and coverage against `selectedUniversal`.
- Only then submit the isolated package to Leaner for native compilation.

PreLean preparation is not proof closure or Lean verification.
