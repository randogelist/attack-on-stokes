import Lake
open Lake DSL

package «Zeta3Irrational» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

require «PrimeNumberTheoremAnd» from git
  "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git" @ "5365476bb7e0988aaeb959174f4a06734f34bb6c"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "aa936c36e8484abd300577139faf8e945850831a"

lean_lib «Zeta3Irrational»
lean_lib «Zeta3Anchor»

@[default_target]
lean_lib «Zeta3Original»

lean_lib Zeta3MathlibCompatibility where
  roots := #[]
  globs := #[.one `Mathlib.NumberTheory.Real.Irrational]
