# Odd-zeta A-Tierable soft-closure register

Status: PREPARED_SOURCE. **SOFTCLOSED = assumed for this conditional investigation**,
not proved, kernel-audited, certified, or usable as unconditional supply.

Donor source: [exact Stokes revision 2ee776e7](https://github.com/randogelist/attack-on-stokes/tree/2ee776e74c45f7ac65e15591e3def12dedebbdbd/langlands-assembly/LanglandsAssembly).
The copied standalone donor modules retain original declarations/namespaces.
Sharp AHVRPNT, literal GRH, the selected native registry, and scalar HVR
definitions are exact excerpts with only their import wrappers changed.
The sibling full-AHVR / AHVRPNT signature register is copied verbatim under
upstream/ for reference; its reduced-rational-modulus alternative is NOT
silently identified with this package's controlled-prime phase.

| ID | Input | Classification |
| --- | --- | --- |
| AX01 | `QQRHIdentification` | SOFTCLOSED_ASSUMED |
| AX02 | `HVRBernsteinGrowth` | SOFTCLOSED_ASSUMED |
| AX03 | `HVRPositiveResolvent` | SOFTCLOSED_ASSUMED |
| AX04 | `PrincipalAHVR` | SOFTCLOSED_ASSUMED |
| AX05 | `PrincipalAHVRPNT` | SOFTCLOSED_ASSUMED |
| AX06 | `AHVRPNT_UNCONDITIONAL` | SOFTCLOSED_ASSUMED |
| AX07 | `PrimitiveDirichletGRH` | SOFTCLOSED_STANDING |
| AX08 | `ATierableDirichletGRHIdentities.IdentityPackage` | SOFTCLOSED_ASSUMED |
| AX09 | `HXY_THREE_FUNCTION_SPACE_EQUIVALENCES` | SOFTCLOSED_ASSUMED |
| AX10 | `CAYLEY_RH_A_TIER_CLOSURE_ATLAS` | SOFTCLOSED_ASSUMED |
| AX11 | `ArithmeticHilbertVectorResolvent` | SOFTCLOSED_STANDING_TEXT_ONLY |
| O1 | `PhaseData` | SOFTCLOSED_NEW_ADMISSION |
| O2 | `CircleRealization` | SOFTCLOSED_NEW_ADMISSION |
| O3 | `JensenInput` | SOFTCLOSED_NEW_ADMISSION |
| GP | `mixedCell_le_variation` | NATIVE_WORK_PASS |
| O4 | `HistoricalScalarHVRReadout / HVRMixedPacket` | OPEN_RESEARCH |

## New explicit opt-in layer

Module: `OddZetaConditional.SoftAxioms`.
Candidate native target: `+OddZetaConditional.SoftAxioms:leanArts`.
The original compiled receiver and its statements remain unchanged.
O1–O3 are newly admitted provider objects, not claimed imported theorems.
The historical axioms are copied from the registry; literal GRH is
independently admitted as authorized groundwork. The actual mixed circle
adapter and Jensen estimate remain visible custom axioms.
The full AHVR source signatures are retained as text only: importing their
entire donor dependency closure is not attempted. The elementary GP
positive cell bound already passed in the original receiver; no separate
historical GP theorem with exact provenance was recovered.

## Reduced conditional capstones

`AttackOnZeta.SoftAxioms.ODD_ZETA_FROM_MIXED_HVR` takes the single remaining
research provider `HVRMixedPacket (circle k hk)`.

`AttackOnZeta.SoftAxioms.ODD_ZETA_FROM_HISTORICAL_SCALAR_HVR` instead takes
`HistoricalScalarHVRReadout k hk`, matching the original scalar complex
packet type and its exact epsilon-exponential variation predicate:
    norm(F(m,0)) = sqrt(E_m).
This is a norm equality, not the ill-typed scalar/function equality.
It requires a compatible packet and growth estimate across the SAME
varying moduli and determinant phases. Historical scalar growth for a
fixed packet, principal variation one, or characterwise bounds with
conductor-dependent constants do not supply this new assertion.
No O4 inhabitant or irrationality axiom is declared.

The new adapter is not yet Lean-checked; O1–O3 proofs and O4 remain open
as unconditional mathematical obligations. The only remaining research
input relative to the stated soft-closure assumptions is O4.
The prior native pass applies only to original commit 2ee776e74c45f7ac65e15591e3def12dedebbdbd,
module OddZetaConditional, run 47597164407 job 145916796258, exit 0.
No worker assigned for the new target, no request submitted, no local Lean,
Lake, hashing, kernel audit, evidence promotion or project goal change.

## Weight-seven single-seed specialization

Status: STRONG_A_TIER_CANDIDATE / PREPARED_SOURCE (not yet a native work pass).

The opt-in module [Zeta7SeededClosure.lean](../OddZetaConditional/Zeta7SeededClosure.lean)
implements the explicitly authorized additional soft admissions, on the same
phase and circle selected by the existing SoftAxioms module. The prior generic
radius-1/4 register remains intact.

| ID | Exact input | Classification |
| --- | --- | --- |
| O1 | `selectedPhase : PhaseData 3` | SOFTCLOSED_REUSED_ADMISSION |
| O2 | `selectedCircle : CircleRealization selectedPhase` | SOFTCLOSED_REUSED_ADMISSION |
| O3a | `mellinAtSeed : MellinPointwiseInput selectedPhase selectedCircle radius` | SOFTCLOSED_NEW_ADMISSION |
| O3b | `jensenAtSeed : JensenInputAt selectedPhase selectedCircle radius` | SOFTCLOSED_NEW_ADMISSION |
| O4 | `SeedAdmission := AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING selectedPhase` | OPEN_SEED_CERTIFICATE |

O3a and O3b are newly declared fixed-radius custom axioms, not recovered
historical theorem proofs. They use the actual shared phase and regularized
circle. They do not assert the seed admission. No new O4 axiom is permitted.

Seed coordinates: delta = 1/400, rho = 1/500. Exponent = 399/400.
The numerical inequalities are supplied by the existing receiver's proof
terms; their native status for the new target has not been established.
`ValidSeed` checks the coordinates and the full cofinal arithmetic condition.
`AdmissibleRealization` is the subtype of such valid seeds. This fixed
specialization does not pretend to implement a general variable-delta search.

Prepared receiving declarations:

* `ZETA7_ADMISSIBLE_REALIZATION_NONEMPTY_IFF`:
  Nonempty AdmissibleRealization iff SeedAdmission.
* `ZETA7_SELECTED_SEED_TO_O4`: SeedAdmission implies existence of the
  small-circle scalar packet.
* `ZETA7_IRRATIONALITY_FROM_SEED_ADMISSION`: SeedAdmission implies
  Irrational (oddZeta 3), with O1/O2/O3a/O3b supplied.
* `ZETA7_SINGLE_SEED_WITNESSED_CLOSURE`: Nonempty AdmissibleRealization
  implies Irrational (oddZeta 3).

A native pass of this receiver alone would validate conditional formal
architecture only. The witnessed soft-A closure signal requires an actual
proof of SeedAdmission or of Nonempty AdmissibleRealization from the
designated groundwork, and matching native evidence without any additional
unapproved research axiom. Failed seed attempts are indeterminate.
No such inhabitant is declared here. The selected-seed O4 is the single
remaining input relative to the designated soft admissions. The original
historical HVR O4 remains a separate route.

New candidate native target: `+OddZetaConditional.Zeta7SeededClosure:leanArts`.
No compiler request for this new module has been submitted. No local Lean,
Lake, hashing, kernel audit, goal change, or provider pin change.
