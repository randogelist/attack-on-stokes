# Unified MMSM Mathlib foundation

**Prefix receiver: static recorded Mathlib import closure complete; native compilation not run. Capped/Frontier extension: partial, uncompiled.** One canonical `Mathlib.*` source namespace with no external Mathlib package requirement. There are 1,583 staged Mathlib modules; the enabled Lake globs select exactly 1,433 modules (4,405 internal Mathlib edges, zero unresolved recorded imports). The 150 other sources are staged but excluded from the build. The prior 1,431-module Common/Window/Action closure, source graph and compiler scopes remain scoped to those original targets. The two additional prefix modules are Measure.Real and Typeclasses.SFinite. New sources match pinned upstream Git blob identifiers; see `PREFIX_SOURCE_CLOSURE.json`, `provenance/PREFIX_GRAPH.json` and `FRONTIER_STAGE.json`. The source header graph is not native elaboration, declaration closure, or theorem evidence. Eight pinned non-Mathlib dependencies remain external.

## Native producer and receiver targets

| Target | Scope |
| --- | --- |
| `+MMSMFoundationCore:leanArts` | Original 871-module core; default unchanged |
| `+MMSMFoundationImports:leanArts` | Original 1,431-module Mathlib producer |
| `+MMSMFoundation:leanArts` | Original Common/Window/Action receiver |
| `+MMSMFoundationPrefixImports:leanArts` | 1,433-module prefix producer, importing the original producer |
| `+MMSMFoundationPrefix:leanArts` | Prefix producer and verbatim 14-module project receiver |

See `PREFIX_COMPILER_SCOPE.json` for the newly enabled targets. Use the same exact source revision and assigned E worker for producer then receiver, and establish compatible reuse by matching native evidence. `CACHE_HANDOFF.md` remains the original handoff contract. No duplicate provider, external Mathlib requirement, toolchain or dependency-lock change.

## Capped/Frontier staging

`CappedTightness.lean` is an isolated narrow-import candidate: it replaces the umbrella `Mathlib.Tactic` import with `Mathlib.Tactic.Linarith`, uses the lower-level Bochner.Basic indicator formula via `setToFun_indicator_const`, and preserves the theorem statements. Its proof and module resolution are uncompiled. `Frontier.lean` is a verbatim source copy. Both are excluded from Lake globs and no full Frontier target is enabled until the remaining 59 discovered imports are extracted and the graph is closed. `FRONTIER_STAGE.json` gives the exact incremental graph, source identities and pending frontier. The live production callers and caches remain unchanged. No native compile request or evidence promotion.
