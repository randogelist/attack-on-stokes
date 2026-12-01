# Current extraction status — after Batch 67

**Static source work only.** `!=!` records exact source availability; it is not Lean verification.

## Native FDSN gauge

| Layer | Status |
| --- | ---: |
| Construction chain | **7/7 `!=!`** |
| Immediate support | **12/12 `!=!`** |
| Deeper support | **18/18 `!=!`** |
| Third support | **24/24 `!=!`** |
| Fourth-layer unique frontier | **27 open** |
| New Lean verification | 0 |

The native residual-force gauge remains the FDSN construction and extraction root. The external OpenAI package is retained only as an optional singular-seed provider.

[Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Third support](FDSN_NATIVE_GAUGE_THIRD_SUPPORT.md) · [Deeper support](FDSN_NATIVE_GAUGE_DEEP_SUPPORT.md) · [Immediate support](FDSN_NATIVE_GAUGE_SUPPORT.md)

## Source totals

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Additional Library root copies | 5 |
| Additional native-gauge direct copies | 33 |
| **Total direct Lean copies in `LeanCutout`** | **1083** |
| Manifest-managed sources statically closed | 901 |
| Additional native-gauge files statically closed | 3 |
| Total direct copies pending transitive closure | 179 |
| Remaining provenance blockers | 0 |
| Unresolved endpoint source records | 0 |

`TimeBump`, exact-revision `SingularClosure.Contracts`, and `FDSN.ModalEnergy` are statically import-closed relative to pinned Mathlib. All other direct cuts and the 27-module fourth frontier remain separate static closure obligations.

No theorem statement, evidence classification, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new content hash computation was performed.

[Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
