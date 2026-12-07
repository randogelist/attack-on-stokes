# Lean Nativizer 05 — N5-01

**Status: the local finite-trace import closure passed its native worker build.**

Root: `Mathlib.Order.SetNotation` at [Mathlib db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d), Lean 4.33.0. All 80 recursively discovered Mathlib source modules (20257 source newline characters) are vendored with the upstream module identities and Apache 2.0 license intact. The source blobs match upstream at extraction commit `f516cb247ab7115a5586a2eabfec543da097e630`; the static header graph has no missing Mathlib import. This is not a Lean import-environment inspection.

The original `Nativizer05.lean` receiver exercises finite-budget exhaustion and indexed-window membership. The `+BTierLeanTreeMirror.MMSM.FiniteTraceCheck:leanArts` target checks the exact public endpoint from the live package and its set-valued client interface.

[FINITE_TRACE_CLOSURE.json](FINITE_TRACE_CLOSURE.json) records the source import walk from that target. It reuses 80 local Mathlib modules and includes the 195 reached Aesop, Batteries, ImportGraph, and Qq modules from their pinned revisions. The package has no Lake dependency downloads. All remaining import edges go to the pinned Lean toolchain.

At source `7186d0b9fa9a09948bd0dea01fcd317717e5c30e`, `leaner-e-02` finished
`+BTierLeanTreeMirror.MMSM.FiniteTraceCheck:leanArts` with exit zero and retained
the build on E:. The native work pass is scoped to the isolated package and
exact request `mmsm-finite-trace-closure-7186d0b9-e02-r1`, run `47718497100`,
attempt `1`.

Do not load the same canonical Mathlib modules from the isolated cut and upstream Mathlib into a single environment. A later unified local foundation must resolve module ownership before switching the actual MMSM caller. The existing Mathlib package pin remains unchanged. A source-level integration candidate now connects the live MMSM finite-window exhaustion proof to a project-owned `Init`-only predicate core, without importing a second canonical Mathlib module. The exact candidate and its limitations are recorded in `caller-integration.json`. No verified caller/import-replacement credit is claimed.

The live B-Tier package has its own [local import inventory](../../B-Tier-Lean-Tree-Mirror/LOCAL_IMPORT_CLOSURE.json) and worker check.
