# Current extraction status — after Batch 64

**Static source work only.** `!=!` is exact source availability with explicit storage scope; it is not Lean verification.

## Active lane — native FDSN gauge support closure

The native residual-force gauge remains the active construction route:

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

### Direct construction chain

```text
ResidualForce          !=!
  → ResidualLocality   !=!
  → ResidualAdmission  !=!
  → JointResidual      !=!
  → LocalizedResidual  !=!
  → FamilyRealization  !=!
  → Main               !=!
```

**`!=!` Direct native FDSN gauge chain complete: 7/7.**

| Item | Status |
| --- | --- |
| Exact source | `randogelist/Methboke@fb78468d9a9e3b6586b06b3461d485a4127a37e3` |
| Native source root | `LeanCutout/MethbokeFull/Material` |
| Indexed native gauge endpoints | 8 |
| Direct copied gauge-chain modules | 7/7 |
| Next lane | Supporting-import frontier |
| Independent transitive copy closure | Open |
| New Lean verification | 0 |

The OpenAI Navier–Stokes package remains only an optional singular-seed provider. It is not the FDSN construction root.

[Native FDSN gauge register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Batch 64 cutout receipt](FDSN_NATIVE_GAUGE_CUTOUTS.md) · [Machine receipt](FDSN_NATIVE_GAUGE_CUTOUTS.json)

## Source totals

| Scope | Count |
| --- | ---: |
| Manifest-managed copied Lean files | 1045 |
| Manifest-managed sources statically closed | 901 |
| Manifest-managed sources with open transitive closure | 144 |
| Additional Library root copies | 5 |
| Additional native-gauge direct copies | 4 |
| Total direct Lean copies in `LeanCutout` | 1054 |
| Total direct copies pending transitive closure | 153 |
| Remaining provenance blockers | 0 |
| Unresolved endpoint source records | 0 |
| New Lean verification | 0 |

The remaining native FDSN work is supporting-import and transitive direct-copy closure at the same exact revision. Exact submodule and Library source availability does not silently promote direct-copy closure.

No theorem statement, evidence classification, provider pin or Netcup request changed. No Lean, Lake, kernel audit or new hash computation was performed.

[Complete provenance receipt](PROVENANCE_RECOVERY.md) · [Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
