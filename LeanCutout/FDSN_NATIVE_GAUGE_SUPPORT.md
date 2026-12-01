# Native FDSN gauge support — Batch 65

**Static exact-source work only.** `!=!` means exact source availability through a direct copy or the pinned `MethbokeFull` submodule. It does not mean Lean verification or transitive closure.

## Immediate support — 12/12 `!=!`

| Storage | Count |
| --- | ---: |
| Direct exact-revision copies | 4 |
| Exact pinned submodule sources | 8 |
| Full upstream source readbacks | 12/12 |
| New Lean verification | 0 |

### New direct cuts

- `MethbokeAddon.EhrenfestObstruction.CrossTransport`
- `MethbokeAddon.FeffermanFamily.LocalDifferential`
- `MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution`
- `MethbokeAddon.FDSN.TimeBump`

All four are placed under the exact `fb78468d9a9e3b6586b06b3461d485a4127a37e3` copied-source root. `TimeBump` is statically closed relative to pinned Mathlib; the other three expose deeper project imports.

### Exact submodule-backed support

- `MethbokeAddon.FeffermanFamily.FamilyContracts`
- `MethbokeAddon.FDSN.LocalizedPair`
- `MethbokeAddon.FDSN.FamilyContracts`
- `MethbokeAddon.FDSN.FamilySmallness`
- `MethbokeAddon.FDSN.LocalizedFront`
- `MethbokeAddon.FDSN.ActiveTriad`
- `MethbokeAddon.FDSN.LocalizedPairSeparation`
- `MethbokeAddon.FDSN.LocalizedForceSeparation`

These eight are active references inside `LeanCutout/MethbokeFull/Material` at the same exact revision. Historical copies at other revisions are not substituted.

## Native route status

```text
native gauge chain        7/7 direct copies      !=!
immediate support        12/12 source available !=!
transitive support        18 next imports        OPEN
Lean verification                                 0
```

The next dependency frontier contains 18 unique non-Mathlib modules, beginning with `EhrenfestObstruction.PhysicalForcing`, `SingularClosure.Contracts`, `WeakFouriermanB.PhysicalNonlinear`, `WeakFouriermanB.InitialFrontAdmission`, and `FeffermanFamily.LocalBlowup`.

[Machine-readable support register](FDSN_NATIVE_GAUGE_SUPPORT.json) · [Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Direct-chain receipt](FDSN_NATIVE_GAUGE_CUTOUTS.md)
