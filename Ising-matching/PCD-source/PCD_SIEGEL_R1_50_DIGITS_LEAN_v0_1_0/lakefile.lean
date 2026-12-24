import Lake
open Lake DSL

package pcd_siegel_r1_50 where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib PCDSiegelR1 where
  roots := #[`IntegerCertificate, `RootCertificate, `FiniteSixBonds]

@[default_target]
lean_exe pcd_siegel_r1 where
  root := `Main
