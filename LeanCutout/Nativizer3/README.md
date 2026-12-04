# Lean Nativizer 3 — Set and order-notation source cutout

This isolated Lake candidate vendors the complete statically observed Mathlib module-import closure of:

- `Mathlib.Order.SetNotation` (80 modules including the root)
- `Mathlib.Data.Set.Basic` (143 modules including the root)

The union contains **144 unmodified upstream Lean files**, with **39,967 source newline characters**. All 302 internal Mathlib import edges resolve inside this directory, and the published staged source Git blob identities were matched against upstream at the pinned revision. The remaining explicit imports are toolchain modules or pinned non-Mathlib packages; these packages are not copied in this batch.

Upstream: [Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). Original source notices and Apache 2.0 license are retained. The `provenance/` files list each upstream source path, existing Git blob identity, and parsed import edges. `MANIFEST.json` records the import-closure and dependency boundary.

## Candidate build interface

Package: `LeanCutout/Nativizer3`. Default target: `Nativizer3SetOrder`. The entrypoint imports both roots. Original Mathlib module and declaration names are preserved. The local Mathlib library uses upstream core elaboration options; upstream project-wide weak lint flags are omitted in this partial source package. The Lake configuration and dependency lock are prepared from the live package's pins and the external packages' pinned manifests, **not generated or validated by executing Lake**.

Do not combine this candidate with a second Mathlib provider in a single Lake workspace. The active MMSM package still uses its existing external Mathlib and no caller import is replaced in this batch. Moving a caller onto this cutout requires covering all its Mathlib imports, checking dependency/package compatibility, and a separately authorized native worker build. The inventory is an explicit module-import closure, not a proof of declaration minimality or closure over every non-import elaboration resource.

No Lean, Lake, kernel audit, CI submission, or explicit hashing was performed for this source batch. No native work pass or theorem certification is claimed. Preserve the existing MMSM project goal and compatible E: caches.
