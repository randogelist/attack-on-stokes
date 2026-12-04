# Nativizer 01 — Real.Basic source closure

Pinned source: [Mathlib db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d); Lean 4.33.0.
Previous published checkpoint: 3a55672e62e0e3a5318f9068bdd17bcb16c961a7.

| Static measure | Count |
| --- | ---: |
| Mathlib source modules | 504 |
| Physical Lean source lines | 132163 |
| Unresolved Mathlib imports | 0 |
| Non-Mathlib boundary imports | 185 |
| Original upstream module identities matched | 504/504 |

All collected modules are reachable from `Mathlib.Data.Real.Basic` according to the recorded import graph. The original source paths and license are retained. The source and graph checks are not Lean compilation.

## Isolated receiver

Package: `LeanCutout/NativeMathlib/Nativizer01`. Default target: `Nativizer01Real`.
The package supplies a local `Mathlib` library, not the remote full Mathlib dependency. External Lean/Init/Std and exact-pinned third-party packages remain outside this source closure. The Lake configuration and receiver have been prepared, not executed. The native worker must check compatibility, including external package/widget assets and module resolution, before any work-pass claim. A static source-inventory checker is included but has not been run on the full extracted tree.

Do not combine this local Mathlib provider with the full Mathlib package in the live MMSM target: duplicate module identities would make that unsafe. To integrate the live common endpoint, the probability-measure import closure must also be collected or otherwise supplied through a coherent single provider. The active caller and main MMSM Lake dependency are unchanged.

No local Lean/Lake/kernel execution, worker submission, certification, database admission or binary publication has occurred.
