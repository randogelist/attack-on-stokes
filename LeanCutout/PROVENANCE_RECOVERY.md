# Remaining provenance recovery

The exact-pin source-readback lanes E01–E05 are complete: **88/88 source records `!=!`**. Five records remain blocked before they can become ordinary extraction work.

## E06 — AHVR external foundation

The pinned AHVRPNT consumer at `03d04eadf1a3f54943ee2020a54492f552deaab7` names an external relative dependency at `../../ahvr-4330-v1/project`, but does not establish its exact Git repository and revision.

| Module | Required recovery |
| --- | --- |
| `AHVRAssembly` | repository, exact revision, source path, full source readback |
| `AHVRBuild` | repository, exact revision, source path, full source readback |
| `AHVRCharacter` | repository, exact revision, source path, full source readback |

## Unresolved endpoint source records

| ID | Declaration | Blocker |
| --- | --- | --- |
| C1 | `equivalence_iff_obstruction_transfer` | Exact published `NSEABReduction.lean` module revision not established |
| C2 | `Emperor.ANALYTICAL_EMPORER_IDENTITY` | Exact repository, revision and source path not recovered |

These are provenance blockers, not missing theorem proofs. No replacement revision, reconstructed local module, or cross-revision assumption may clear them.

The independent copied-source lane remains unchanged at 1045 files, of which 901 are statically import-closed relative to their pinned foundation and 144 still have open transitive copied-source closure. The submodule source-readback completion does not silently promote those copied files.

[Machine-readable queue](PROVENANCE_RECOVERY.json) · [Current extraction status](CURRENT_EXTRACTION.md)
