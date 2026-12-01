# Native FDSN gauge cutouts — Batch 64

**Static source extraction only.** `!=!` means exact pinned source availability, not Lean verification or theorem closure.

## Direct gauge chain — complete 7/7

| Module | Status | Batch |
| --- | --- | ---: |
| `MethbokeAddon.FDSN.ResidualForce` | `!=!` | 48 |
| `MethbokeAddon.FDSN.ResidualLocality` | `!=!` | 63 |
| `MethbokeAddon.FDSN.ResidualAdmission` | `!=!` | 64 |
| `MethbokeAddon.FDSN.JointResidual` | `!=!` | 64 |
| `MethbokeAddon.FDSN.LocalizedResidual` | `!=!` | 64 |
| `MethbokeAddon.FDSN.FamilyRealization` | `!=!` | indexed copy |
| `MethbokeAddon.FDSN.Main` | `!=!` | indexed copy |

Exact source revision:

```text
randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3
```

Batch 64 reproduces these exact upstream Git blob identities:

| Module | Blob identity |
| --- | --- |
| `ResidualAdmission` | `2945e4f1c255493e8a8fad717eb3b4cc495827f8` |
| `JointResidual` | `daefbc3240280fcaa4fa2d103aeb1a8548e3bd91` |
| `LocalizedResidual` | `1fac5aec2d78a88a1f54c5a5033f6b6f832fc803` |

No separate content hash was computed.

## Native construction spine

```text
ResidualForce
  → ResidualLocality
  → ResidualAdmission
  → JointResidual
  → LocalizedResidual
  → FamilyRealization
  → Main
```

The direct construction spine is now physically present in the consumer checkout. This makes the native residual-force gauge—not the optional OpenAI seed package—the root of the FDSN extraction architecture.

## Remaining support frontier

The direct chain is not yet a statically closed import root. The next cutout work is its support layer:

- `EhrenfestObstruction.CrossTransport`
- `FeffermanFamily.LocalDifferential`
- `WeakFouriermanB.PhysicalEnstrophyEvolution`
- `FeffermanFamily.FamilyContracts`
- `FDSN.LocalizedPair`
- `FDSN.FamilyContracts`
- `FDSN.FamilySmallness`
- `FDSN.LocalizedFront`
- `FDSN.ActiveTriad`
- `FDSN.LocalizedPairSeparation`
- `FDSN.LocalizedForceSeparation`
- `FDSN.TimeBump`

Some are already direct copies at other exact source revisions or are available in the exact pinned submodule. No cross-revision alias will be inferred. The `fb78468` direct-copy lane must use that exact revision.

[Machine-readable receipt](FDSN_NATIVE_GAUGE_CUTOUTS.json) · [Endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Current extraction status](CURRENT_EXTRACTION.md)
