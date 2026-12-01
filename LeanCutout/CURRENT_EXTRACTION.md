# Current extraction status — after Batch 50

**Static source work only.** `!=!` means an exact source is available through a readback-matched direct copy or an exact pinned Git submodule with upstream source readback and a registered native path. It is not a Lean compilation or theorem proof.

## Current totals

| Scope | Count |
| --- | ---: |
| Directly copied Lean files | 1045 |
| Copied files statically closed relative to their pinned foundation | 901 |
| Copied files with transitive closure still open | 144 |
| Exact pinned full-source snapshots | 13 |
| Batch 49 OpenAI dependency sources completed | 10 |
| Batch 50 H12 source records completed | 8 |
| H12 E02 source records remaining | 38 |
| Exact submodule paths still awaiting per-source readback across E02–E05 | 70 |
| Unresolved endpoint source records | 2 |
| New Lean verification | 0 |

## Completed — E01 OpenAI forced singularity sources

`!=!` The exact `openai/NavierStokesAndEuler` source tree is pinned at `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` through [`NavierStokesAndEulerFull`](NavierStokesAndEulerFull). Its ten immediate E01 dependencies have exact upstream source readback and registered native paths. See [`EXTERNAL_SOURCE_SNAPSHOTS.json`](EXTERNAL_SOURCE_SNAPSHOTS.json).

## Active — E02 H12 / SingularClosure

`!=!` Batch 50 registered the eight highest-impact sources at the exact `572fd9e…` Methboke snapshot:

- `SixChannels`, `PhysicalParseval`, `PeriodicCover`, `FourierIntegral`.
- `FourierPressure`, `GalerkinTimeDerivative`, `SmoothSixOrthogonal`, `SobolevLimitBounds`.

Progress: **8/46 read back; 38 remain.** See [`H12_SUBMODULE_READBACKS.md`](H12_SUBMODULE_READBACKS.md).

The next source-readback cluster is:

1. `HighOrderEstimate`.
2. `CoordinateAverageOrthogonal`.
3. `PhysicalEnstrophy`.
4. `CanonicalRhsSobolev`.
5. `FourierSobolevOperators`.
6. `InfiniteScalarProduct`.
7. `SobolevPressure`.

The historical blocker counts overlap; source-readback progress must not be interpreted as an additive theorem-closure count.

## Remaining lanes

| Lane | Records | Condition |
| --- | ---: | --- |
| E02 — H12 / SingularClosure | 38 remaining | Exact `572fd9e` gitlink paths present |
| E03 — FDSN-R3 historical | 7 | Exact `572fd9e` gitlink paths present |
| E04 — FDSN historical | 9 | Exact `87ab6b4` gitlink paths present |
| E05 — FDSN / Ehrenfest primary | 16 | Exact `fb78468` gitlink paths present |
| E06 — AHVR external foundation | 3 | Exact external pin unknown |

C1 `equivalence_iff_obstruction_transfer` and C2 `Emperor.ANALYTICAL_EMPORER_IDENTITY` remain separate exact-provenance recovery tasks.

No theorem statement, evidence classification, active Spine build, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new hash computation was performed.

[Current JSON status](CURRENT_EXTRACTION.json) · [H12 readback register](H12_SUBMODULE_READBACKS.json) · [External snapshot register](EXTERNAL_SOURCE_SNAPSHOTS.json) · [Copied-source manifest](MANIFEST.json)
