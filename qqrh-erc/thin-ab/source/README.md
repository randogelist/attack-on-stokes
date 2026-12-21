# QQRH Part A and Part B with external Mathlib

This offline source candidate keeps the original fixed-score proof. Its source revision is 4548d32bd2f8ce716880247637b24e21cdf6623e on main in randogelist/attack-on-stokes. It derives from the QQRH Native AB package for that revision.

## Entry and dependency

The entry is [QQRH_PartA.Combined](qqrh-part-a/QQRH_PartA/Combined.lean). It retains these original declarations in `QQRHPrimeRootArithmetic.PartA`.

```lean
theorem after_partB : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  partA_score PartB.partB

theorem partAB : _root_.RiemannHypothesis :=
  after_partB cofinal_of_project_cap
```

This archive contains project sources only. All 28 imports of the full Mathlib library across 27 project files have been removed. The project still requires Lean 4.33.0 and the pinned external library because Mathlib defines `_root_.RiemannHypothesis`, the zeta function, complex analysis and many proof tools. The source of that proposition is `Mathlib.NumberTheory.LSeries.RiemannZeta`.

For the repository check, the manifests point to the existing pinned NativeMathlib433 package in the repository’s LeanCutout/NativeMathlib directory. The Lean sources match QQRH-Thin-AB-4548d32b.zip. The manifests require no network access.

## What changed

| Source measure | Previous selection | This selection |
|---|---:|---:|
| Project modules reached from partAB's module | 875 | 871 |
| Additional project modules for the audit | 0 | 1 |
| Bundled Mathlib and support modules | 6,824 | 0 |
| Mathlib and support modules reached by imports | 6,824 | 6,138 |
| Whole-library imports | 28 | 0 |
| Project lines including audit and imports | 122,818 | 123,026 |
| Project lines excluding import statements | 121,253 | 120,827 |

The explicit imports add lines. The main entry reaches 5,877 Mathlib modules and 261 supporting modules. These counts come from a static traversal. They do not measure proof size, execution time or the smallest possible dependency set.

[ENDPOINTS.tsv](ENDPOINTS.tsv) lists the 23 theorems, five definitions and one structure removed. They include the alternate `fromFixedBound` and `directRH` path and the unused threshold and score bounds. The two axiom reports dedicated to those deleted RH theorems were removed with them. The original proof still uses `score_eq_zero_of_lt_four` and `score_eventually_zero`. No definition in [CX_this](qqrh-part-b/CX_this.lean) changed. The [score](qqrh-part-b/QQRH_PartB/Spine/Score.lean), Part A, Part B, the project-cap cofinal argument and the final applications retain their original definitions or proof bodies.

[QQRH_PartA.Audit](qqrh-part-a/QQRH_PartA/Audit.lean) imports the combined theorem. The combined theorem has no import back to the audit. The six corollaries `factor16_of_CX_this`, `rh_of_CX_this`, `cofinal_of_CX_this`, `partB_score_tail`, `partB_factor16` and `unified` retain their names and proofs there. Code that uses them should import the audit. The default Part A library includes it. All original QQRH examples and reports are preserved across the two paths.

| Original QQRH checks in source | Proof and imports | Additional audit |
|---|---:|---:|
| Examples | 4 | 4 |
| Type checks | 8 | 3 |
| Axiom reports | 32 | 11 |

## Proof scope and validation

The original Part A takes the Part B witness and derives RH from cofinal slopes alone. Its body remains `fun _ => rh_of_cofinal`. Both the cofinal proof and Part B's reflection use the project cap and the same underlying compact arithmetic estimate. This reduction supplies no independent prime-root proof of that estimate.

All 871 project modules on the main path occur in the saved declaration graph of the original proof. The one historical module deliberately absent from the combined project and external sources is `RHRed.Explicit`. Its only recorded contributions are the generated equations `Formalism.MainNotions.GlobalTheoryTheory.psi0.eq_1` and `RHRed.Box.wave.eq_1`. Both source definitions remain. The original [GaussianAbel](qqrh-part-b/QQRH_PartB/Spine/GaussianAbel.lean) proof still unfolds both functions. Lean must be able to generate their equations there. This is a specific point to verify together with implicit instances, simplifier registrations, notation and tactics under the narrower imports.

Static checks covered archive readback, local manifests, module ownership, import reachability, original QQRH proof text and presence of reports. The original ZIP was prepared offline without Lean compilation, a kernel audit, CI submission or ERC measurement. Earlier proof checks cannot certify this candidate.

[MODULES.tsv](MODULES.tsv) indexes the project sources. [CHANGES.tsv](CHANGES.tsv) describes edits relative to the preceding native package. [EXTERNAL_IMPORTS.tsv](EXTERNAL_IMPORTS.tsv) maps direct imports to callers. [DEPENDENCIES.json](DEPENDENCIES.json) lists the pinned revisions and transitive external module names. [ORIGINAL_EDGES.tsv](ORIGINAL_EDGES.tsv) is historical evidence from the original partAB graph.
