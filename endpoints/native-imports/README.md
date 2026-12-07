# Native import register

This directory is the canonical home of generated import inventories and
verified caller-level replacements.

| File | Meaning |
| --- | --- |
| `direct-external.tsv` | Current direct external imports and callers |
| `project-imports.tsv` | Current project importer/import pairs |
| `external-imports.tsv` | Transitive external import inventory |
| `mathlib-imports.tsv` | Transitive Mathlib-only inventory |
| `replacements.tsv` | Reviewed `!=!` caller/import replacements |
| `zeta3-a-tier.json` | Verified stable zeta-three native-import aliases and their exact parameterized A-Tier work-pass binding |
| `grand-rh-a-tier.json` | Prepared strict parameterized Grand-RH consequence interface |
| `grand-rh-arithmetic-a-tier.json` | Prepared strict parameterized Grand-RH arithmetic interface |
| `plsi-a-tier.json` | Prepared strict parameterized PLSI/Ramanujan consequence interface |
| `universal-rh-a-tier.json` | Prepared strict parameterized Universal/Grand consequence interface |
| `dedekind-routes-a-tier.json` | Prepared strict parameterized Dedekind route and certificate interface |
| `dirichlet-grh-a-tier.json` | Prepared strict parameterized Dirichlet-GRH identity and frontier interface |
| `closure-contract-a-tier.json` | Prepared strict parameterized investigation-package contract |
| `exact-master-a-tier.json` | Prepared strict parameterized PLSI/HVR/AHVRPNT/Universal/arithmetic master |
| `mirrors/*.json` | Source-pinned manifests for symlinked source-free `.olean` audits |

The former root `MATHLIB_IMPORTS.md` was a dated generated snapshot. It also
contained paths to deleted E0-E6 and former B-Tier trees, so it is archived at
`archive/MATHLIB_IMPORTS_2026-12-04.md` and must not be read as a current
meter. The former long-form register is similarly preserved at
`archive/README_2026-12-04.md`.

A refresh is a separate workflow action. Do not infer current counts from an
archive, and do not run Lean, Lake, kernel audits, or hashing in the assistant
workspace. A verified replacement remains scoped to its exact caller and
source evidence; it does not by itself close an endpoint.

## Unified MMSM foundation (prepared source)

See [mmsm-foundation.json](mmsm-foundation.json) for the isolated shared foundation, its closed import graph and prepared producer/receiver targets. This is not a verified `!=!` replacement or native work pass.

The [live B-Tier import closure](../../B-Tier-Lean-Tree-Mirror/LOCAL_IMPORT_CLOSURE.json)
records the local source provider, compile-time assets, and the worker target
that checks the public aggregate and the remaining project modules.

## Zeta-three strict import links (verified native work pass)

The stable import modules are `OddZetaConditional.NativeImports` and
`OddZetaConditional.NativeImports.Zeta3`. They expose an axiom-clean,
parameterized zeta-three root while keeping raw and sharp providers explicit.
The exact assigned-worker check passed at source
`90630248a6cdb1f3a0b066f4e0b3e65bf7472684`: all eleven roots and their
transitive kernel dependency closures use only `propext`, `Classical.choice`,
and `Quot.sound`. See [zeta3-a-tier.json](zeta3-a-tier.json) and the exact
[evidence record](../../attack-on-zeta/zeta3-native/evidence/zeta3-atier-native-imports-20261206-e08-r1.json).

The alias layer is not a closed unconditional theorem until one exact provider
proposition is supplied by a theorem-backed project endpoint. Final
certification, database admission, and published binary supply remain separate.

## Langlands strict parameterized import surfaces (prepared)

`LanglandsAssembly.NativeImports` now re-exports eight parameterized surfaces:

- `NativeImports.GrandRH`: structural consequences from an explicit
  `GRAND_RH_PLUS` proof or an explicit Dedekind-transfer package and proof;
- `NativeImports.Arithmetic`: arithmetic Grand RH, finite prime-Laguerre
  control, and all-universe transport from an explicit arithmetic bridge
  package and explicit family theorem;
- `NativeImports.PLSI`: global/local PLSI conservation and Ramanujan from
  explicit adapters, local-zero domination, and an explicit family theorem;
- `NativeImports.Universal`: Universal/Grand consequence records and
  Universal-RH-plus from explicit cross-family conditions and explicit
  Dedekind or Grand-RH proofs;
- `NativeImports.DedekindRoutes`: the four explicit Dedekind-to-Grand-RH
  forward routes, their proof-carrying certificate, and the optional reverse
  subfamily equivalence chain. The copied QQRH/Riemann extension remains
  outside the strict surface;
- `NativeImports.DirichletGRH`: the closed Dirichlet equivalence atlas and the
  RH-to-GRH frontier theorems from an explicit identity package and explicit
  lift or HVR adapters. The selected copied `identities` inhabitant is not
  re-exported;
- `NativeImports.ClosureContract`: a generic investigation package built from
  explicit forward conditions, with every RH-level conclusion projected only
  after an explicit Dedekind-RH proof;
- `NativeImports.ExactMaster`: a fully parameterized exact master whose Cayley
  identities, Langlands family, HVR, AHVR, AHVRPNT, PLSI adapters, local
  Satake data, arithmetic realization, coverage, and equivalence conditions
  are all explicit.

The historical `SoftATier...` files remain as provenance and selected-wrapper
experiments, but their closed axiom-carrying declarations are not re-exported
by the strict umbrella. The default `LanglandsAssembly` aggregate now imports
the strict umbrella. The former broad aggregate is preserved explicitly as
`LanglandsAssembly.FullAudit`, and the selected Soft-A subset as
`LanglandsAssembly.LegacySoftATier`.

Worker mirror manifests build each strict root, create a symlink to the
compiled library, remove the original library from `LEAN_PATH`, hide the
package proof sources, reject any transitive local import whose module name
contains a `SoftATier` component, and re-run a transitive kernel axiom audit
through the symlinked `.olean` tree.

A symlinked compiled-library mirror cannot remove an axiom already recorded in
a theorem. It only proves that the selected parameterized roots are usable
without their proof sources and that their compiled dependency closures contain
no nonstandard axiom. The Langlands entries remain prepared until their
matching mirror jobs finish successfully.
