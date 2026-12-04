import Lake

open Lake DSL

require "leanprover-community" / "plausible" @ git "b7eb3304aeae834b12dda98993a37f6a41f6f0bb"
require "leanprover-community" / "LeanSearchClient" @ git "5f4d51b81cbd3f6b32b156bfad9056621a040404"
require "leanprover-community" / "importGraph" @ git "16f02aa7642864af59f1ff0e384a015994db9118"
require "leanprover-community" / "proofwidgets" @ git "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957"
  with NameMap.empty.insert `errorOnBuild
    "ProofWidgets failed to reuse pre-built JS code."
require "leanprover-community" / "aesop" @ git "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e"
require "leanprover-community" / "Qq" @ git "92c15be17b7caf78c2ad767ec40f89052d908d81"
require "leanprover-community" / "batteries" @ git "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d"

package StokesNativizer04ENNReal where
  fixedToolchain := true

lean_lib Mathlib where
  globs := #[`Mathlib.+]
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩]

@[default_target]
lean_lib Nativizer04ENNReal
