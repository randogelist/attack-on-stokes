# Current extraction status — after Batch 62

**Static source work only.** `!=!` is exact source availability with explicit storage scope; it is not Lean verification.

## Active lane — native FDSN gauge

The active extraction route is now the repository's native residual-force gauge:

\[
(U,p,F)\longmapsto
\left(
U+h,\;
p,\;
F+\partial_t h-\nu\Delta h
 +(U\cdot\nabla)h
 +(h\cdot\nabla)U
 +(h\cdot\nabla)h
\right).
\]

| Item | Status |
| --- | --- |
| Exact source | `randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3` |
| Native source root | `LeanCutout/MethbokeFull/Material` |
| Indexed native gauge endpoints | 8 |
| Direct copied gauge/FDSN roots | 3 |
| Independent transitive copy closure | Open |
| New Lean verification | 0 |

The dependency order is:

```text
ResidualForce
  → ResidualLocality
  → ResidualAdmission
  → JointResidual
  → LocalizedResidual
  → FamilyRealization
  → Main
```

The OpenAI Navier–Stokes package is retained only as an optional singular-seed provider. It is not the FDSN construction root. The native gauge action, support control, force admission, localized realization and seed-to-family map are the primary route.

[Native FDSN gauge register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Machine register](../endpoints/FDSN_NATIVE_GAUGE.json)

## Source provenance closure

`!=!` **The source-provenance queue remains complete: 5/5 recovered, 0 blockers.**

| Scope | Result |
| --- | ---: |
| Organized exact-pin lanes E01–E05 | 88/88 `!=!` |
| Constructive entrypoint source records C1–C4 | 4/4 `!=!` |
| Former provenance blockers | 5/5 recovered `!=!` |
| Remaining provenance blockers | **0** |
| Unresolved endpoint source records | **0** |

## Independent copied-source lane

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Manifest-managed sources statically closed | 901 |
| Manifest-managed sources with open transitive closure | 144 |
| Additional Library root copies | 5 |
| Total direct Lean copies in `LeanCutout` | 1050 |
| New Lean verification | 0 |

The remaining source work is the independent direct-copy transitive import graph, now prioritized by the native FDSN gauge chain. Exact submodule and Library source availability does not silently promote direct-copy closure.

No theorem statement, evidence classification, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new hash computation was performed.

[Complete provenance receipt](PROVENANCE_RECOVERY.md) · [Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
