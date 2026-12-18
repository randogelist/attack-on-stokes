# OZDI AX-augmented PreLean input selection

Branch: main  
Target: FDSN_OZDI_TRANSFER / OZDI  
Mode: PreLean preparation  
Status: source prepared; not compiled or worker-verified

## Selected inputs

The opt-in root is:

- `PreLean/AX_main.lean`
- `PreLean/RH_CofinalQQRH_To_OZDI.lean`
- `PreLean/RH_COFINAL_QQRH_OZDI_PRELEAN.md`

It imports the existing structural receiver and the selected input modules.
It does not change `PreLean/main.lean` or the default target.

### From the uploaded 48-entry master register

| Register entry | Treatment | Reason |
|---|---|---|
| A05 | Not used as a standalone RH input | It is an RH/theta-zero equivalence. An equivalence does not itself supply either side. |
| A06 | Imported through the FDSP2 theorem adapter | Use the current theorem source rather than duplicate its conclusion as a new axiom. |
| A10 | Imported through the FDSP2 theorem adapter | Joint germ independence is available as a theorem source. |
| A11 | Imported through the FDSP2 theorem adapter | Ordinary shifted derivative subfamily is available as a theorem source. |
| A16 | Included as an explicit arithmetic AX input | von-Mangoldt divisor identity. |
| A39-A42 | Included as explicit finite-slope QQRH inputs | Retained separately from the additional cofinal input. |
| A46 | Included with its separate AngularMaster.QQRH-shaped predicate | Do not silently identify its source type with the root QQRH predicate. |
| A43-A45, A47-A48 | Not imported into this target | Angular-profile/factorial endpoints are not currently used by the OZDI principal-channel spine. |

### Additional cofinal QQRH input

The user has explicitly authorized cofinal slope existence as an additional
input. It is registered separately as `cx_cofinal_qqrh : CofinalQQRH` in
`SelectedAXInputs.lean`, and the file derives a selected sequence
`cofinalQQRHSlope n` with slope at least `n+1` and a QQRH certificate at
every index. This is a new explicit assumption, not one of A39-A42 or A46,
and not a theorem derived from their finite slope statements.

## Separate RH input

`cx_classicalRH` is an explicit CX assumption in
`SelectedAXInputs.lean`. It is not mislabeled as A05.

### Principal AHVR

`AHVR.principal_character_ahvr` is an existing theorem, not a new AX.
Its source is the AHVR-4330 donor under
`LeanCutout/Library/AHVR-4330-v6/.../AHVRBuild.lean`.
The actual donor package is not yet attached to this Lake target, so the
prelean root records the dependency but does not counterfeit the witness
with a duplicate axiom.

## Deliberately not assumed

1. Cofinal QQRH is included as the separate CX `cx_cofinal_qqrh`; it is not derived from A39-A42 or A46.
2. P-admission / FunctionalAnnihilation. The existing source records
   `OZDI ↔ PFA`; assuming PFA would assume an equivalent-strength endpoint.
3. RH-to-PFA. This remains the explicit open provider `RHToPFA`.
4. Any tensor spectral completeness or first-chaos coercivity theorem.

## Files

- `PreLean/Spine/SelectedAXInputs.lean`
- `PreLean/Spine/FDSP2Inputs.lean`
- `PreLean/AX_main.lean`

## Evidence boundary

This is static source preparation only. No local Lean execution was
performed. No authorized native E-worker request has been submitted.
The existing historical work-pass receipts apply only to their recorded
source revisions and do not certify these new files.

The next authorized prelean check should compile the opt-in root and run
`#print axioms` on `selected_inputs_available`,
`finiteArithmeticAX_available`, `selected_slope_sequence_spec`, and
`ozdi_of_rh_and_cofinal_qqrh`. The new provider
`RHAndCofinalQQRHToPFA` must remain explicit until its arithmetic derivation
is supplied.
