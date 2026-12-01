# AHVR Library source cutouts — Batch 61

`!=!` **The final three provenance records are recovered.**

The immutable versioned Library archive `AHVR-4330-v6.zip` (`file_0000000074588243b694003a9dc7fac8`, version `1`) contains the exact full sources:

- `AHVRAssembly.lean`
- `AHVRBuild.lean`
- `AHVRCharacter.lean`

All three were read in full and copied into native repository paths. The same archive contains all twelve AHVR project roots and a bundled `dependencies.tar.gz` carrying the complete Compact-GRH, HVR-Three and HVR-Resolvent source projects.

## Package foundation

| Item | Exact value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.0` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| AHVR source roots | 12 |
| Recovered direct roots | 3 |
| Bundled path dependencies | Compact GRH, HVR Three, HVR Resolvent |

This closes source provenance only. The package README describes historical local build/audit behavior, but Batch 61 does not execute Lean, Lake, a kernel audit, or promote any historical receipt.

[Machine-readable register](AHVR_LIBRARY_SOURCE_CUTOUTS.json) · [Current extraction status](CURRENT_EXTRACTION.md)
