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
