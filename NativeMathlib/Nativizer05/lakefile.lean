import Lake

open Lake DSL

package Nativizer05 where
  fixedToolchain := true

lean_lib Aesop where
  roots := #[]
  globs := #[`Aesop.+]

lean_lib Batteries where
  roots := #[]
  globs := #[`Batteries.+]
  leanOptions := #[⟨`linter.missingDocs, true⟩]

lean_lib ImportGraph where
  roots := #[]
  globs := #[`ImportGraph.+]

lean_lib Qq

lean_lib Mathlib where
  globs := #[`Mathlib.+]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩
  ]

lean_lib BTierLeanTreeMirror where
  roots := #[]
  globs := #[`BTierLeanTreeMirror.+]

@[default_target]
lean_lib Nativizer05
