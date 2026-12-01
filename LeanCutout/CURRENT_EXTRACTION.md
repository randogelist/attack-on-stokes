# Current extraction status — after Batch 49

**Static source work only.** `!=!` means an exact source is available through a readback-matched direct copy or an exact pinned Git submodule with upstream source readback and a registered native path. It is not a Lean compilation or theorem proof.

## Current totals

| Scope | Count |
| --- | ---: |
| Directly copied Lean files | 1045 |
| Copied files statically closed relative to their pinned foundation | 901 |
| Copied files with transitive closure still open | 144 |
| Exact pinned full-source snapshots | 13 |
| Resolved indexed source identities | 170/170 |
| Unresolved endpoint source records | 2 |
| New Lean verification | 0 |

## Batch 49 — E01 OpenAI forced singularity sources

`!=!` **E01 source availability is complete.** The exact upstream repository is pinned at `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` through [`NavierStokesAndEulerFull`](NavierStokesAndEulerFull). The gitlink was independently read back at consumer commit `7fce5234bcca1d3c3820e89b84fa49d847f93075`.

The ten immediate dependencies of the copied periodic and whole-space theorem roots were retrieved from that exact revision and registered in [`EXTERNAL_SOURCE_SNAPSHOTS.json`](EXTERNAL_SOURCE_SNAPSHOTS.json). The full upstream snapshot also supplies their deeper project imports. Static import closure and Lean buildability have not been assessed.

The supported indexed roots remain the directly copied files:

- `NavierStokes.PeriodicPaper.periodic_corollary` in `NavierStokes/PeriodicPaperTheorem.lean`.
- `NavierStokesR3.theorem_1_1_with_dissipation` in `NavierStokes/R3/Theorem.lean`.

No theorem statement, evidence classification, active Spine build or Netcup request changed.

## Remaining lanes

| Lane | Records | Present source condition | Next action |
| --- | ---: | --- | --- |
| E02 — H12 / SingularClosure | 46 | Exact `572fd9e` gitlink paths present | Per-source readback in dependency-impact order |
| E03 — FDSN-R3 historical | 7 | Exact `572fd9e` gitlink paths present | Per-source readback |
| E04 — FDSN historical | 9 | Exact `87ab6b4` gitlink paths present | Per-source readback |
| E05 — FDSN / Ehrenfest primary | 16 | Exact `fb78468` gitlink paths present | Per-source readback |
| E06 — AHVR external foundation | 3 | Exact external pin unknown | Recover repository and exact revision first |

The 78 E02–E05 records are already located inside exact pinned Methboke snapshots. They are not absent source files; their new native references await individual upstream source readback. A redundant copied-source closure should be built only where a standalone slice is needed.

The next dependency-impact order for E02 begins with:

1. `SingularClosure.SixChannels` — currently blocks 99 copied files transitively.
2. `SingularClosure.PhysicalParseval` — 79.
3. `SingularClosure.PeriodicCover` — 58.
4. `SingularClosure.FourierIntegral` — 50.

These impact counts overlap and do not represent independent totals.

## Separate provenance recovery

Two endpoint records remain unresolved independently of the dependency lanes:

- C1 `equivalence_iff_obstruction_transfer`: exact published `NSEABReduction.lean` pin not established.
- C2 `Emperor.ANALYTICAL_EMPORER_IDENTITY`: exact repository and revision not recovered.

The three AHVR dependency module names are also known, but the AHVRPNT revision does not pin the external AHVR source revision.

[Current JSON status](CURRENT_EXTRACTION.json) · [External snapshot register](EXTERNAL_SOURCE_SNAPSHOTS.json) · [Batch-48 reorganization snapshot](REMAINING_EXTRACTION.md) · [Main copied-source manifest](MANIFEST.json)
