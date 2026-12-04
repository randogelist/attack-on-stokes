# Lean Nativizer 3 — pinned Mathlib source cutout

Status: **STATIC_SOURCE_IMPORT_CLOSURE_ONLY — uncompiled**.

The isolated Lake candidate vendors the complete statically observed Mathlib module-import closure of:

- `Mathlib.Order.SetNotation` (80 modules including the root)
- `Mathlib.Data.Set.Basic` (143 modules including the root)
- `Mathlib.Data.Real.Basic` (504 modules including the root)

The deduplicated union contains **504 unmodified upstream Lean files**, with **132,163 source newline characters**. Batch N3-02 adds 360 distinct Mathlib source modules and 92,196 newlines to the first set/order cutout. All 1355 internal Mathlib import edges resolve inside this directory, and all staged source Git blob identities match the pinned upstream identities. Explicit imports outside Mathlib are toolchain modules or pinned non-Mathlib packages, not copied here.

Upstream: [Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). Original source notices and Apache 2.0 license are retained. The `provenance/` files list each upstream source path, existing Git blob identity, and parsed import edges. `MANIFEST.json` records the graph and dependency boundary.

## Candidate build interface

Package: `LeanCutout/Nativizer3`. The two independent entrypoint targets are:

- `Nativizer3SetOrder`: both original set/order roots, still the default target.
- `Nativizer3RealBasic`: the newly extracted `Mathlib.Data.Real.Basic` root, which already contains both previous roots in its transitive Mathlib closure.

Both use the same local `Mathlib` library, with upstream canonical module names. The Lake configuration and dependency lock are prepared, not validated by executing Lake. The original source files have not been edited. Three additional non-Mathlib dependencies use the existing live project's pins; all eight pinned non-Mathlib packages remain external. ProofWidgets retains an error-on-build guard for compatible prepared JS cache reuse; widget cache availability and other non-import resources are not established by this static check.

## Integration boundary

Do not combine this candidate with a second Mathlib provider in a single Lake workspace. Nativizer 3 does not change any live MMSM caller or its dependency pin. The probability-measure import tree is not included as a closed root yet. The copied source-header closure is not declaration minimality or closure over every non-import elaboration resource. Native compiler verification requires separate explicit E: worker and target authorization. No local Lean, Lake, kernel audit, CI submission, or explicit hashing was performed. No native work pass, final certification, database admission, or proof closure is claimed.
