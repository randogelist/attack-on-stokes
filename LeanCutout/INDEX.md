# LeanCutout index

`LeanCutout/` is a supporting source, provenance, and packet workspace. It is not part of the routine MMSM reparse set. The reduced authoritative input is recorded in [`endpoints/ROOT_INPUT.md`](../endpoints/ROOT_INPUT.md), and the active theorem assembly is [`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean).

## Retained exact source snapshots

- [Methboke full snapshot register](METHBOKE_SUBMODULES.json) — one retained gitlink at `fb78468d9a9e3b6586b06b3461d485a4127a37e3`, including the integrated historical 16-module source-readback lane.
- [External Navier–Stokes source snapshot register](EXTERNAL_SOURCE_SNAPSHOTS.json) — the retained `NavierStokesAndEulerFull` gitlink.

These snapshots provide source availability only. They are not current compilation, theorem-audit, or certification evidence.

## MMSM and Spine packets

- [Compile-packet workspace](CompilePackets/README.md)
- [Spine bridge sources](CompilePackets/Spine/BridgeSources/Spine/Bridges/)
- [Canonical MMSM endpoint register](../endpoints/MMSM_ENDPOINTS.json)
- [Canonical B-Tier tree](../B-Tier-Lean-Tree-Mirror/)

## Retained supporting source clusters

- [Consolidated versioned Library source provenance](LIBRARY_SOURCE_CUTOUTS.md) — C1, C2, and the three recovered AHVR roots; 5/5 provenance records recovered, zero blockers.
- [AHVRPNT copied source](AHVRPNT/) and [AHVRPNT packet](CompilePackets/AHVRPNT/)
- [HVR copied source](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/) including the same-layer generalized [`HXYThreeSpaces.HXY`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/HXYThreeSpaces/HXY.lean) cutout.
- [Explicit H_XY native compile target](CompilePackets/RemoteHVR/) — Lake target `HXYCutout`; source preparation alone is not a work pass.
- [Historical package inventory](HISTORICAL_PACKAGES.json) and [overview](HISTORICAL_PACKAGES.md)
- [Native FDSN gauge import closure](FDSN_NATIVE_GAUGE_IMPORT_CLOSURE.json)
- [Copied-source manifest](MANIFEST.json)

These clusters are not routine MMSM inputs. They remain until their source trees and consumers complete a coordinated file-by-file retirement or migration.

## Historical static registers

`BATCH_69_IMPORT_CLOSURE.json`, `BATCH_71_IMPORT_CLOSURE.json`, `BATCH_72_IMPORT_CLOSURE.json`, `BATCH_73_IMPORT_CLOSURE.json`, and `BATCH_74_ENDPOINT_COVERAGE.json` describe completed static extraction and selector passes. They do not establish Lean compilation, bridge closure, proof certification, or publication.

No extraction, source-availability, or selector record should be read as a work pass unless a separate exact source-bound native result explicitly says so.
