# Unified MMSM Mathlib foundation

The live B-Tier package uses this directory as its source provider. Its
[import inventory](../../../B-Tier-Lean-Tree-Mirror/LOCAL_IMPORT_CLOSURE.json)
records the additional modules and widget inputs. The build scopes below
describe the separate foundation package and its historical receiver targets.

**Frontier capstone receiver: static recorded Mathlib import closure complete; native compilation not run. Capped extension: partial, uncompiled.** One canonical `Mathlib.*` source namespace with no external Mathlib package requirement. There are 2,030 staged Mathlib modules; the enabled Lake globs select exactly 1,433 modules (4,405 internal Mathlib edges, zero unresolved recorded imports). The other 597 sources are staged but excluded from the build. The prior 1,431-module Common/Window/Action closure, source graph and compiler scopes remain scoped to those original targets. The two additional prefix modules are Measure.Real and Typeclasses.SFinite. New sources match pinned upstream Git blob identifiers; see `PREFIX_SOURCE_CLOSURE.json`, `provenance/PREFIX_GRAPH.json` and `FRONTIER_STAGE.json`. The source header graph is not native elaboration, declaration closure, or theorem evidence. Eight pinned non-Mathlib dependencies remain external.

## Native producer and receiver targets

| Target | Scope |
| --- | --- |
| `+MMSMFoundationCore:leanArts` | Original 871-module core; default unchanged |
| `+MMSMFoundationImports:leanArts` | Original 1,431-module Mathlib producer |
| `+MMSMFoundation:leanArts` | Original Common/Window/Action receiver |
| `+MMSMFoundationPrefixImports:leanArts` | 1,433-module prefix producer |
| `+MMSMFoundationPrefix:leanArts` | Prefix producer and verbatim 14-module receiver |
| `+MMSMFoundationFrontier:leanArts` | Shared prefix producer and 15-module capstone receiver |

`FRONTIER_ASSEMBLY_SCOPE.json` records the isolated capstone target. The original Frontier module imports CappedTightness but the capstone definitions and proofs do not explicitly use its declarations. The isolated candidate removes only that import, preserving all non-import text. The original is retained in `provenance/Frontier.original.lean`. Full umbrella re-export compatibility and native elaboration remain unverified. The canonical live caller is unchanged. Use the same exact source revision and assigned E worker for producer then receiver, and establish compatible reuse by matching native evidence. `CACHE_HANDOFF.md` remains the original handoff contract. No duplicate provider, external Mathlib requirement, toolchain or dependency-lock change.

## Optional capped-burst branch staging

The isolated `CappedTightness.lean` candidate replaces the umbrella `Mathlib.Tactic` import with `Mathlib.Tactic.Linarith`, uses the lower-level Bochner.Basic indicator formula via `setToFun_indicator_const`, and preserves the theorem statements. Its proof and module resolution are uncompiled. The optional capped branch is excluded from Lake globs until all remaining 51 discovered imports are extracted and the graph is closed. `FRONTIER_STAGE.json` records 599 incremental source modules since the original 1,431-module foundation, the exact recorded edges and pending frontier. No native compiler request or evidence promotion; no change to production callers or existing caches.
