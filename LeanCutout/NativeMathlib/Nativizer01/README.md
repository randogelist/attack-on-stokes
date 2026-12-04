# Nativizer 01 — real-number foundation source cutout

Upstream: [Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d), Lean 4.33.0.
Project source input: 1cdf767848b31a3631c54f5aeb859846b1cbdd84. Initial foundational cutout: 9c419f9fd18aab8d98132565a4881bf5eab33ce8.

## Current static scope

| Measure | Count |
| --- | ---: |
| Collected Mathlib source modules | 178 |
| Recorded physical source lines | 51706 |
| Fully collected Mathlib-only subroots | 84 |
| Unresolved Mathlib imports | 79 |
| Non-Mathlib boundary imports | 98 |
| Directly retrieved upstream modules | 92 |
| Reused same-pin source modules | 86 |

The source file for `Mathlib.Data.Real.Basic` is included, but its transitive closure is incomplete. `Mathlib.Data.Rat.Init` and `Mathlib.Tactic.FastInstance` retain their closed Mathlib-only import graphs. See MANIFEST.json for exact per-module source provenance, imports, missing frontier and external package boundary.

Original upstream module paths, source text and Apache-2.0 license are preserved. Source reuse comes from the earlier Nativizer 01 candidate and same-pin project cutouts. This directory is deliberately isolated from active Lake resolution. It does not replace the live Mathlib dependency, and the live MMSM caller is unchanged. No Lean, Lake, kernel audit, compilation, theorem admission or certification has been performed. No closure signal is claimed for Real.Basic.
