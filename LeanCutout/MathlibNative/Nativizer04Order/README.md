# Nativizer 04 — complete-lattice order foundation

Batch N04.4. Static source closure prepared, not compiled.

* Pinned Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
* 144 reused source modules + 64 additional upstream modules.
* 64,834 total upstream Lean source lines (24,867 additional).
* 208/208 source files matched existing upstream Git blob identifiers.
* No unresolved Mathlib import edge in the extracted graph.
* Full source tree is separate from the preceding cutout.

## Receiving target

Package `LeanCutout/MathlibNative/Nativizer04Order`, target `Nativizer04Order`.
The original Mathlib module names are preserved. No external Mathlib package
requirement remains in this isolated Lake package. Non-Mathlib dependencies
are locked to the previous compatible foundation (Batteries, Qq, Aesop,
ImportGraph, Cli, and the Lean toolchain).

The module `Nativizer04Order/CompleteLatticeCore.lean` copies and adapts
the upstream indexed bound/congruence proof chain, using the canonical
complete-semilattice fields. The same source is present in the live package
as `BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore`.
N04.3's alternative window proof now references that local chain. The original
live MMSM caller is unchanged. The source cutout does not contain measure
theory or prove the MMSM analytical input; it is the order foundation.

No Lean execution, native work pass, verified replacement or evidence
promotion is asserted. Do not mix this isolated Mathlib library with the
external Mathlib environment.
