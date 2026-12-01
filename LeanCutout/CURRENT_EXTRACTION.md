# Current extraction status — after Batch 66

**Static source work only.** `!=!` records exact source availability; it is not Lean verification.

## Native FDSN gauge

| Layer | Status |
| --- | ---: |
| Direct construction chain | **7/7 `!=!`** |
| Immediate support | **12/12 `!=!`** |
| Deeper support | **18/18 `!=!`** |
| Third-layer unique frontier | **24 open** |
| New Lean verification | 0 |

The external OpenAI Navier–Stokes package remains only an optional singular-seed provider. The native residual-force gauge is the FDSN construction and extraction root.

[Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Deeper support register](FDSN_NATIVE_GAUGE_DEEP_SUPPORT.md) · [Immediate support](FDSN_NATIVE_GAUGE_SUPPORT.md) · [Direct chain](FDSN_NATIVE_GAUGE_CUTOUTS.md)

## Source totals

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Additional Library root copies | 5 |
| Additional native-gauge direct copies | 14 |
| **Total direct Lean copies in `LeanCutout`** | **1064** |
| Manifest-managed sources statically closed | 901 |
| Additional native-gauge files statically closed | 2 |
| Total direct copies pending transitive closure | 161 |
| Remaining provenance blockers | 0 |
| Unresolved endpoint source records | 0 |

`TimeBump` and exact-revision `SingularClosure.Contracts` are statically import-closed relative to pinned Mathlib. All other new direct cuts and the 24-module next frontier remain separate static closure obligations.

No theorem statement, evidence classification, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new content hash computation was performed.

[Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
