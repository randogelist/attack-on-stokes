import Lake

open Lake DSL

require NativeMathlib433Support from "../../NativeMathlib/Mathlib433Support"

package StokesNativizer04ENNReal where
  fixedToolchain := true

lean_lib Mathlib where
  globs := #[`Mathlib.+]
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩]

@[default_target]
lean_lib Nativizer04ENNReal
