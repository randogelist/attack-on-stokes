# Current extraction status — Batch 68

## Native FDSN gauge

All seven periodic FDSN roots now have complete transitive project imports at Methboke `fb78468d9a9e3b6586b06b3461d485a4127a37e3`. The cutout contains direct copies of all 263 reachable Lean modules. Of these, 36 already had direct paths and Batch 68 added 227. Each consumer file has the same Git blob ID as its pinned source. `!=!`

| Import graph | Count |
| --- | ---: |
| Project modules | 263 |
| Project-to-project import edges | 553 |
| Distinct imports supplied by pinned Mathlib | 66 |
| Unresolved project imports | 0 |
| New Lean verifications | 0 |

Batch 67 listed 27 fourth-layer modules. The pinned source of [PhysicalFourier.lean](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/PhysicalFourier.lean#L5) also imports `QuasiFeffermanB.PhysicalH1Admission`, bringing that layer to 28. Following every import through the leaves gave 14 layers including the roots.

The [dependency register](FDSN_NATIVE_GAUGE_IMPORT_CLOSURE.json) lists the roots, exact source paths and blobs, direct imports, and the 66 external Mathlib modules. Records appear in dependency-first order. The source directories are [Material](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material) and its [_vendor](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor) subdirectory. The register covers static source resolution. A Lean build and theorem-level audit for this import are pending.

## All direct cutouts

| Scope | Direct copies | Statically closed | Pending closure |
| --- | ---: | ---: | ---: |
| Manifest-managed sources | 1,045 | 904 | 141 |
| Additional Library endpoint roots | 5 | 0 | 5 |
| Additional native FDSN gauge sources | 260 | 260 | 0 |
| **Total** | **1,310** | **1,164** | **146** |

The manifest-managed row includes three of the 263 FDSN sources. The separate `MethbokeAddon.FDSNR3.Main` entry remains among the 141 pending manifest sources.

[Native endpoint register](../endpoints/FDSN_NATIVE_GAUGE.md) · [Current machine status](CURRENT_EXTRACTION.json) · [Cutout index](INDEX.md)
