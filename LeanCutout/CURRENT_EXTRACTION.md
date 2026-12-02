# Current extraction status — Batch 70

The cutout contains **3,626 direct Lean files**. Batch 69 established static import closure for 3,312. The [ten unpacked historical packages](HISTORICAL_PACKAGES.md) add 314 Lean files whose transitive imports await assessment. [Package provenance and member paths](HISTORICAL_PACKAGES.json)

## Batch 69 import closure

All 146 files on the Batch 68 pending list now have complete transitive project imports at their recorded package foundations. The source walk reached 2,396 distinct paths and added 2,002 direct Lean copies. At Batch 69 the cutout contained 3,312 direct Lean files and the selected roots had zero pending direct imports. `!=!`

| Root group | Selected files | Reachable project modules |
| --- | ---: | ---: |
| Historical Methboke `572fd9e`, H½ and Euclidean FDSN | 123 | 278 |
| AHVRPNT with recovered AHVR v6 | 12 AHVRPNT + 3 recovered | 898 |
| Historical periodic FDSN, Methboke `87ab6b4` | 3 | 263 |
| Optional OpenAI periodic and Euclidean sources | 2 | 601 |
| Current Euclidean FDSN, Methboke `fb78468` | 1 | 259 |
| Recovered NSE-A / NSE-B obstruction reduction | 1 | 300 |
| Recovered Emperor identity | 1 | 68 |

Rows can share a dependency. The [root-by-root register](BATCH_69_IMPORT_CLOSURE.json) counts each exact consumer path once in its overall total and links the source graphs. Those graphs record the module imports, source paths or archive members, and Git blob identities. Direct copies include the declared non-Mathlib package dependencies. The external Mathlib boundary is recorded by exact revision.

## Package foundations

| Foundation | Selected files | All direct files with static closure |
| --- | ---: | ---: |
| Lean 4.33.0, Mathlib `db584cd6` | 144 | 2,711 |
| Optional OpenAI package, Lean 4.34.0-rc2, Mathlib `85e3a25e` | 2 | 601 |
| **Total** | **146** | **3,312** |

AHVRPNT uses the AHVR v6 package and its bundled compact GRH, HVR Three and HVR Resolvent projects. The pinned release's 15 recorded prerequisite identities agree with the archived package metadata. [AHVR sources and package bindings](ImportClosure69/AHVR.json)

The standalone NSEAB reduction uses its declared Methboke `fb78468` sources. The Emperor endpoint uses the exact Modified NSE v2 sources and its documented NSEAB v5 base, including that package’s variant of `SingularClosure.PeriodicPoincare`. Both versions of the module have separate native paths. [Recovered root bindings](ImportClosure69/RecoveredNSERoots.json)

The two optional singular-seed roots use their upstream release environment. Compatibility with the project’s Lean 4.33.0 environment remains untested. This batch records source closure. Lean compilation, theorem audit and binary certification have separate evidence requirements. [Optional seed graph](ImportClosure69/OptionalSeeds.json) · [Formalization and evidence](../docs/FORMALIZATION.md)

## Periodic FDSN gauge

Batch 68 closed the static project imports of all seven periodic FDSN roots. Its 263-source graph remains available independently. [Periodic FDSN register](FDSN_NATIVE_GAUGE_IMPORT_CLOSURE.json) · [Native gauge endpoints](../endpoints/FDSN_NATIVE_GAUGE.md) · [Current machine status](CURRENT_EXTRACTION.json)
