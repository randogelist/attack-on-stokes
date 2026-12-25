import Lake
open Lake DSL

package Erdos687Jacobs where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib Erdos687Jacobs where
  roots := #[`Erdos687Jacobs]

lean_lib PAP687 where
  roots := #[`PAP687]
