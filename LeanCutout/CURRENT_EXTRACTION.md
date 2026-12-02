# Current extraction status — Batch 71

`!=!` **All 314 archived Lean files across ten packages have static transitive import closure.** The ten graphs cover 635 distinct project paths and have zero unresolved imports and zero cycles. The cutout now contains **3,647 direct Lean files** with static import closure at their respective foundations.

| Package | Archived roots | Reachable project files |
|---|---:|---:|
| [Modified NSE](ImportClosure71/ModifiedNSE.json) | 121 | 421 |
| [Leray–Hopf / GP / BKQR / M7 / Serrin](ImportClosure71/LerayHopfSerrin.json) | 12 | 12 |
| [Critical energy and Serrin bound](ImportClosure71/EnergySerrin.json) | 4 | 4 |
| [Critical BMO hull](ImportClosure71/CriticalBMO.json) | 14 | 20 |
| [Coordinate-plane N02](ImportClosure71/CoordinatePlane.json) | 3 | 4 |
| [Whole-space helical Gram and energy](ImportClosure71/HelicalGram.json) | 132 | 132 |
| [Zero datum and small-class contracts](ImportClosure71/ZeroDatum.json) | 17 | 17 |
| [Initial-time shear analyticity](ImportClosure71/AnalyticFefferman.json) | 3 | 20 |
| [Finite cosine shear source](ImportClosure71/FiniteShear.json) | 3 | 6 |
| [Critical Fourier carrier hierarchy](ImportClosure71/H12Hierarchy.json) | 5 | 5 |

Modified NSE reuses all 300 dependencies from its historical base, including the NSEAB v5 variant of `SingularClosure.PeriodicPoincare`. Twenty additional Methlib sources serve the BMO and shear packages. The coordinate-plane graph includes both the bundled `NSE_NOH.lean` and the FIX16 version selected by its launcher. The graph counts overlap wherever packages use the same source.

Nine packages resolve against the Lean and Mathlib 4.33.0 releases. The whole-space helical Gram package resolves against 4.34.0-rc1. Each graph records whether its Mathlib revision came from a package lock, a declared default cache project, or a matching release selected for this inspection. The verification covered project source imports up to these external foundations. Fresh Lean compilation and theorem verification have separate evidence requirements.

[Closure register and foundation pins](BATCH_71_IMPORT_CLOSURE.json) · [New source provenance](ImportClosure71/SupportSources.json) · [Offline static checker](ImportClosure71/check_imports.py)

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
