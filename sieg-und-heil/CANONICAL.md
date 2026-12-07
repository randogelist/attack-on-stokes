# MASTER_PACKAGE — canonical current B-Tier index

This file identifies the current source architecture inside `sieg-und-heil`.
Older V1–V7 modules are retained as development history and are not the
canonical front door.

## Canonical public front door

```lean
MasterPackage.PublicFrontdoorV8.MASTER_PACKAGE_MINIMAL_PUBLIC_CONDITIONAL_CLOSURE_V8
```

Source module:

```text
MasterPackage/PublicFrontdoorV8.lean
```

Current classification:

```text
B-Tier / A-Tierable candidate source
native work check: NOT ESTABLISHED
final certification: NONE
database admission: NONE
published theorem binary: NONE
```

## One master identity

The AHVR formulation is one sector-indexed proposition:

```lean
MASTER_FORMULATION_AHVR U AX :=
  ∀ sector : MasterSector, AHVRSectorStatement U AX sector
```

with sectors:

```text
zeroLine
onePoint
affineCorrelation
affineTail
twinPair
goldbachReflection
```

The exact six-sector normal form is in
`MasterPackage/MasterObligations.lean`.

## Registered AX linkage

The minimal AX-linked master packet is:

```lean
MasterPackage.MasterObligationsV3.MinimalAXLinkedSectorObligations
```

Direct sector obligations:

```text
ZERO_LINE
AFFINE_CORRELATION
AFFINE_TAIL
GOLDBACH_REFLECTION
```

Registered-object links:

```text
ONE_POINT:
  AX_PRINCIPAL_AHVRPNT
  + literal character-wise statistic identification

TWIN_PAIR:
  AX_HVR_BERNSTEIN
  + ExactRatioReadout
  + BernsteinMomentIdentification
  + registered Bernstein radius-one edge
```

The enriched HVR-resolvent/principal-AHVR/principal-AHVRPNT twin coordinate
atlas is optional and lives in `RegisteredTwinRibs.lean`.

## Five formulations

The current common representation spine is `FiveFormulationsV3.lean`.

```text
AHVR
  <-> GP trace moments
  <-> HVR Hausdorff moments
  <-> BKQR two-moment tower
  <-> Herglotz profile
```

Current reduction status:

```text
AHVR <-> GP
  proposition-level frontier

GP <-> HVR
  theoremic after GPTraceHausdorffIdentification

HVR <-> BKQR
  theoremic from one Hausdorff moment tower

BKQR <-> Herglotz
  proposition-level analytic frontier
```

## Challenger layer

`ChallengerAtlasV4.lean` records six exact Challenger propositions at their
appropriate specialization faces:

```text
zeroLine          <-> Universal RH
affineTail        <-> Dickson
fixedShift        <-> Hardy–Littlewood
twinPair          <-> Twin Prime
goldbachReflection<-> Strong Goldbach
sharpAHVRPNT      <-> AHVRPNT
```

The two restricted faces are important:

```text
affineCorrelation -> fixedShift <-> Hardy–Littlewood
onePoint          -> sharpAHVRPNT <-> AHVRPNT
```

No claim is made that the stronger left-hand sectors are equivalent to the
weaker restricted Challengers.

## Current frontier

The canonical unresolved frontier is:

```lean
MasterPackage.Frontier.MASTER_FRONTIER
```

and closes the package through:

```lean
MasterPackage.Frontier.MASTER_FRONTIER_CLOSES_V8
```

Frontier categories:

```text
Direct sectors:
  ZERO_LINE
  AFFINE_CORRELATION
  AFFINE_TAIL
  GOLDBACH_REFLECTION

Registered AX links:
  ONE_POINT_AX_IDENTIFICATION
  TWIN_BERNSTEIN_IDENTIFICATION
  TWIN_HVR_BERNSTEIN_EDGE

Coordinate identification:
  GPTraceHausdorffIdentification

Remaining proposition-level representation ribs:
  AHVR <-> GP
  BKQR <-> Herglotz
```

## Evidence boundary

Every item above is a source-level conditional architecture until its exact
module/source/worker request receives matching native evidence. A native exit
zero is a scoped work pass only. It is not final certification, database
admission, or theorem publication.
