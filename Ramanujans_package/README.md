# Ramanujans_package

Branch: main. Local target: AHVRPNT_RS_SPECIALISATION. Tier: B-Tier.
Status: prepared conditional source, not native-verified.

The frozen repository-wide MMSM goal is unchanged. This lateral package
specializes the existing literal primitive-character AHVRPNT hypothesis
to the actual moving Rankin--Selberg response, then receives the finite
unramified Ramanujan exponent 1/4. The initial arithmetic scope is Q.

Public module: RamanujansPackage
Future native target: +RamanujansPackage:leanArts
Toolchain: leanprover/lean4:v4.33.0; path dependencies reuse the existing
LanglandsAssembly and NativeMathlib433 sources. No cache or CI change.

## Exact target

    AHVRPNT_RS_SPECIALISATION F :=
      AHVRPNT -> RSLocalL1Bound F

Here AHVRPNT is the proposition AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL,
not a call to its historical selected axiom. F is explicit Rankin--Selberg
family data. Local L1 boundedness is quantified over all represented pi and
all admissible positive-length compact intervals, at every integer X >= 2.

## Conditional spine

    AX01 literal AHVRPNT, actual response and target
      + WX01 fixed finite Dirichlet-test domination
      -> bounded RS compact-test sequences
      + WA01 compact-test functional realization
      -> RSLocalL1Bound
      + AX02 exact unramified RS coefficient readout
      + WA02 cutoff residual / cosine norm / integrability
      -> normalized individual coefficient bound
      + WA03 finite Satake block recovery / scale envelope
      -> RAMANUJAN_1_4

The primary specialization receiver needs only WX01 and WA01. WA02 and WA03
are downstream; they are not required to state or receive the local target.
No Grand RH, Universal RH, global PLSI, LocalZeroDomination, or historical
HVR-Satake transport is a premise of this new receiver.

See [B-Tier.txt](B-Tier.txt) and
[Spine/ENDPOINTS.json](RamanujansPackage/Spine/ENDPOINTS.json).

## Evidence and scope

No new axioms or sorry placeholders are declared in the original strict receiver sources.
The ordinary theorem parameters are unresolved where indicated. Importing
historical source does not establish that the receiver is free of transitive
custom axioms; a matching native dependency audit would be needed. No Lean,
Lake, kernel audit, hashing, compile submission or proof admission was
performed. Lake dependency layout and proof elaboration remain unverified.

An arbitrary RSFamily is not the actual automorphic universe. Concrete
coverage, Euler-product identification, archimedean data, and existence of
safe intervals must be supplied for all desired representations and primes.
The finite-test domination mechanism is a sufficient open research target,
not a theorem of Dirichlet AHVRPNT and not claimed necessary.

Source basis: 894c02aa66263c56e8b026d5817722eb41d6e699.
Observed workflow provider: randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.

## User-authorized axiom-assisted spine

See [Spine/Axiomatic/README.md](RamanujansPackage/Spine/Axiomatic/README.md).
The separate target `+RamanujansPackage.Spine.Axiomatic.Main:leanArts`
uses five named conditional edge axioms to assemble the frozen endpoint and
downstream quarter-power law. The unresolved family-specific bridge premises
remain explicit. This is a work-check scaffold, not an unconditional proof,
not a native pass, and not a replacement for the strict default import.
Shared bridge definitions are now in Spine/Contracts.lean.

## Next work-check and WX01 normal form

The exact diagnostic module is
`+RamanujansPackage.Spine.Axiomatic.WorkCheck:leanArts`.
It imports the unchanged axiom-assisted capstone and checks the primary
and full signatures with expected axiom dependencies documented separately.
See [work-check manifest](RamanujansPackage/Spine/Axiomatic/WORK_CHECK.json).

The original WX01 contract permits the empty test family. Under AHVRPNT
it is equivalent to weak RS test boundedness. The separate
`WX01_TransportNormalForm` strict proof candidate records this; it does not
enter the axiom-assisted target. Actual non-circular transport remains open.

## Literature-input extension

See [Literature](RamanujansPackage/Spine/Literature/README.md).
The new receiver constructs the existing BridgeInputs from exact actual
Rankin–Selberg literature readouts, five separately named LIT_DERIVED
formal inputs, and the explicit open WX01 provider. It does not introduce
GRH, Ramanujan, or WX01 as a literature theorem. The old five receiver
axioms remain; the new layer is prepared, not native-verified.

The operator supplied a matching successful terminal receipt and axiom
inventory for the earlier Axiomatic.WorkCheck at 7b8b5d44 (worker 02,
run 48427024099, attempt 1). The historical pass remains source-bound,
and is not evidence for the new literature receiver.
