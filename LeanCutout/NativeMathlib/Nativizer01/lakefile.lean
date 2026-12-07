import Lake

open Lake DSL

require NativeMathlib433Support from "../Mathlib433Support"

package StokesNativizer01Real where
  fixedToolchain := true

lean_lib Mathlib where
  globs := #[`Mathlib.+]
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩]

@[default_target]
lean_lib Nativizer01Real
