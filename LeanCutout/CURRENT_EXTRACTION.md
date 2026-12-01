# Current extraction status — after Batch 65

**Static source work only.** `!=!` records exact source availability; it is not Lean verification.

## Native FDSN gauge

\[
(U,p,F)\mapsto
\left(U+h,\;p,\;F+\partial_t h-\nu\Delta h
 +(U\cdot\nabla)h+(h\cdot\nabla)U+(h\cdot\nabla)h\right).
\]

| Layer | Status |
| --- | ---: |
| Direct construction chain | **7/7 `!=!`** |
| Immediate support | **12/12 `!=!`** |
| Direct immediate-support copies | 4 |
| Pinned-submodule immediate support | 8 |
| Deeper unique non-Mathlib frontier | **18 open** |
| New Lean verification | 0 |

The external OpenAI Navier–Stokes package remains only an optional singular-seed provider. The native residual-force gauge is the FDSN construction and extraction root.

[Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Immediate support register](FDSN_NATIVE_GAUGE_SUPPORT.md) · [Direct-chain receipt](FDSN_NATIVE_GAUGE_CUTOUTS.md)

## Source totals

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Additional Library root copies | 5 |
| Additional native-gauge direct copies | 8 |
| **Total direct Lean copies in `LeanCutout`** | **1058** |
| Manifest-managed sources statically closed | 901 |
| Additional native-gauge files statically closed | 1 |
| Total direct copies pending transitive closure | 156 |
| Remaining provenance blockers | 0 |
| Unresolved endpoint source records | 0 |

`TimeBump` is statically import-closed relative to pinned Mathlib. The other new direct support cuts and all deeper dependencies remain separate static closure obligations.

No theorem statement, evidence classification, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new hash computation was performed.

[Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
