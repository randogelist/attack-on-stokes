# Lean Nativizer 05 — N5-01

**Status: static Mathlib module-import closure; isolated receiving package prepared; native build not requested.**

Root: `Mathlib.Order.SetNotation` at [Mathlib db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d), Lean 4.33.0. All 80 recursively discovered Mathlib source modules (20257 source newline characters) are vendored with the upstream module identities and Apache 2.0 license intact. The source blobs match upstream at extraction commit `f516cb247ab7115a5586a2eabfec543da097e630`; the static header graph has no missing Mathlib import. This is not a Lean import-environment inspection.

The isolated `Nativizer05.lean` receiving target exercises the finite-budget exhaustion and indexed-window membership facts used by the live MMSM Window caller. The package has no external Mathlib requirement. Non-Mathlib imports remain external through the pinned Lean toolchain and the upstream locked packages; see `closure.json` for their direct frontier and `lake-manifest.json` for the package lock. The package configuration and theorem bodies are uncompiled.

Do not load the same canonical Mathlib modules from the isolated cut and upstream Mathlib into a single environment. A later unified local foundation must resolve module ownership before switching the actual MMSM caller. The existing Mathlib package pin remains unchanged. A source-level integration candidate now connects the live MMSM finite-window exhaustion proof to a project-owned `Init`-only predicate core, without importing a second canonical Mathlib module. The exact candidate and its limitations are recorded in `caller-integration.json`. No verified caller/import-replacement credit is claimed.

Native work-check candidate: package `NativeMathlib/Nativizer05`, target `Nativizer05`. Explicit assignment of the source commit, package, target and native E worker is required before execution. No assistant-local Lean/Lake/kernel audit, explicit hashing, CI dispatch, final certification or evidence promotion took place.
