# Unified MMSM Mathlib foundation

**Static recorded Mathlib import closure complete; native compilation not run.** The unified canonical `Mathlib.*` source namespace combines the previously separate N04/N05/N06 stages and all subsequently discovered Mathlib imports. The graph contains 1,431 modules and 4,402 internal import edges, with no unresolved edges, cycles or unreachable staged modules. Every source file's existing Git blob identifier matches the pinned Mathlib tree. See `SOURCE_CLOSURE.json`, `MANIFEST.json` and `provenance/COMBINED_GRAPH.json`. This verifies the recorded source header graph, not native elaboration, declaration closure, or a theorem pass. Eight pinned non-Mathlib dependencies and the Lean toolchain remain external.

## Native producer and receiver

One isolated Lake package contains three module targets:

| Target | Scope |
| --- | --- |
| `+MMSMFoundationCore:leanArts` | Original 871-module closed core; default target remains unchanged |
| `+MMSMFoundationImports:leanArts` | All eight required Mathlib roots (1,431 distinct modules) |
| `+MMSMFoundation:leanArts` | Producer plus the verbatim 13-module Common/Window/Action receiving chain |

`FULL_COMPILER_SCOPE.json` records the exact package/target boundaries. The receiver imports the producer and the existing Window and Action modules. Both use the same local Mathlib library and identical pinned dependency lock. Do not build the aggregate Mathlib library unnecessarily. `CACHE_HANDOFF.md` describes the producer-first, same-worker reuse check. The configuration has not been validated by Lake or Lean.

PrefixTightness, CappedTightness (Bochner integration and umbrella tactics), and the complete Frontier are not covered. The original live package is unchanged. Do not mix the local Mathlib provider with a second external Mathlib provider or switch live imports before matching native compilation and reuse evidence. Explicit worker assignment is required. No compiler request, cache mutation, verified caller replacement or evidence promotion is made by this source staging.
