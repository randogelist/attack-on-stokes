# Current extraction status — after Batch 60

**Static source work only.** `!=!` is exact source availability with explicit storage scope; it is not Lean verification.

## Source-index convergence

| Scope | Result |
| --- | ---: |
| Organized exact-pin lanes E01–E05 | 88/88 `!=!` |
| Constructive entrypoint source records C1–C4 | **4/4 `!=!`** |
| Unresolved endpoint source records | **0** |
| C2 exact archive dependency sources | 16/16 read and indexed |

The stale C1/C2 fields in the original constructive-entrypoint register are superseded for source lookup by [`CONSTRUCTIVE_ENTRYPOINT_SOURCE_RECOVERY.md`](../endpoints/CONSTRUCTIVE_ENTRYPOINT_SOURCE_RECOVERY.md). Their mathematical obligations remain unchanged: C1 still has open obstruction-transfer directions, and C2 still has open native integration and universal-admission obligations.

## Independent copied-source lane

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Manifest-managed sources statically closed | 901 |
| Manifest-managed sources with open transitive closure | 144 |
| Additional Library endpoint root copies | 2 |
| Total direct Lean copies in `LeanCutout` | 1047 |
| New Lean verification | 0 |

## Remaining provenance blockers

Only the three external AHVR base modules remain: `AHVRAssembly`, `AHVRBuild`, and `AHVRCharacter`. Their consumer overlay and archive were inspected, but no immutable full-source object or exact Git source revision was recovered.

The next unblocked extraction work is a selected standalone copied-source closure batch. Submodule and Library source availability will not silently promote the independent copy lane.

No theorem statement, evidence classification, active Spine build, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new hash computation was performed.

[Constructive entrypoint amendment](../endpoints/CONSTRUCTIVE_ENTRYPOINT_SOURCE_RECOVERY.md) · [Library source cutouts](LIBRARY_SOURCE_CUTOUTS.md) · [Provenance queue](PROVENANCE_RECOVERY.md) · [Machine status](CURRENT_EXTRACTION.json)
