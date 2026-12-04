# Nativizer 04 — MMSM window set foundations

**Status: static Mathlib import closure and isolated receiving target prepared; uncompiled.**

- Upstream [Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d); Lean 4.33.0.
- Roots: `Mathlib.Order.SetNotation` and `Mathlib.Data.Set.Basic`.
- 144 upstream Lean modules, 39967 source lines; no unresolved Mathlib import edge in the static graph.
- Every copied upstream module and the Apache 2.0 license matched existing upstream Git object identifiers at cutout revision `98ee265e6760f4c2a3d8aef71f873afd812bdd64`.
- `MANIFEST.json` records the graph, provenance, residual external imports and dependency pins.

## Exact isolated receiving target

Package: `LeanCutout/MathlibNative/Nativizer04`  
Lake target: `Nativizer04`  
Declaration: `BTierLeanTreeMirror.MMSM.finiteTraces_exhaust`

The receiving module preserves the original `Windows`, `Windows.admitted`,
`Windows.allAdmitted`, `Windows.admitted_antitone`, `Cost`, `finiteTraces`,
and `finiteTraces_exhaust` source definitions/proof. The endpoint source slice
was also checked against the live caller. The measure-dependent `Windows.Realizes`
and subsequent probability statements are not included.

This Lake package has a local `Mathlib` library with the copied, unchanged module
paths and original declaration names. It has no upstream Mathlib package requirement.
Batteries, Qq, Aesop, ImportGraph and transitive Cli remain external at exact locked
revisions; Lean core remains external. Do not mix this isolated environment with
the live full Mathlib environment, since declaration and module names coincide.

A native work check requires an explicitly assigned E: WSL-Leaner worker.
No Lean, Lake, kernel audit, caller replacement, certification, or binary publication
has occurred. Static closure is not declaration-level minimality, a compilation
result, or a proof of the larger MMSM theorem. Live imports and the shared native
replacement register are unchanged.

## Nativizer 05 compatibility (prepared source only)

The live Window caller at `5a7780be02e755a23730e97b15d2655b14717964` now uses Nativizer05.IndexedSetCore, an Init-only predicate implementation. Nativizer04 deliberately preserves that change. The separate `Nativizer04Compatibility` Lake target imports the original baseline receiver and a verbatim copy of that native core. It prepares five definitional equalities (range, sUnion, sInter, iUnion, iInter), two membership bridges, and the two live proof bodies. The existing `Nativizer04` target remains unchanged. The live comparison module is `BTierLeanTreeMirror.NativeImports.Nativizer04.SetCompatibility`; it is not inserted into the live caller. See `COMPATIBILITY.json`. Both targets remain uncompiled, and no replacement/certification marker is issued.
