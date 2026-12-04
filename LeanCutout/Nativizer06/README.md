# Lean Nativizer 6 — Mathlib set-operations source cutout

Status: **PREPARED_STATIC_SOURCE_COPY — not a native work pass**.

The original Mathlib sources under `Mathlib/` were retrieved from
[leanprover-community/mathlib4@db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).
Copyright headers and original module/declaration names are retained; see LICENSE.

## Scope

- Root: `Mathlib.Data.Set.Operations` (includes `Mathlib.Data.Set.Defs` and `Mathlib.Data.Set.CoeSort`).
- Transitive Mathlib module imports: 75 source files, 19166 source lines, including the root.
- Static header closure: zero unresolved Mathlib imports; all recorded module paths present.
- Non-Mathlib imports: remain external; see SOURCE_MANIFEST.json.
- Lean 4.33.0; the non-Mathlib dependencies are pinned from the existing MMSM package manifest.
- Base project observation: `ecc2d9409efcdfa1883197f1e5c3114f87b63eb6`.

The root provides foundational operations such as `Set.range` and is a source
cutout for later MMSM set/probability nativization. It does not replace the
complete direct imports `Mathlib.MeasureTheory.Measure.Typeclasses.Probability`
or `Mathlib.Data.Real.Basic`.

## Isolation and verification

This candidate package keeps the canonical `Mathlib.*` names. It does **not**
require the full Mathlib package in its Lake configuration. Do not mix it into
a single Lean environment with the original Mathlib modules: that can cause
duplicate declarations or incompatible imports. Do not install it as a new
dependency of the existing MMSM package until the complete caller closure and
module resolution have been checked.

The optional native target is `Nativizer06` in package
`LeanCutout/Nativizer06`. Lake configuration and dependency resolution are
prepared, not validated. Static source imports do not establish all runtime,
plugin, data-file, or elaboration requirements. No Lean, Lake, kernel audit,
CI dispatch, or explicit hashing was performed in the assistant workspace.
An exact E: worker and target assignment is required for compilation.

No existing callers, import replacement register, dependency pin, workflow,
or project goal were changed. No theorem evidence is promoted by this copy.
