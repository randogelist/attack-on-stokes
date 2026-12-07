import Lake
open Lake DSL
package nseConditional where
  version := v!"0.1.0"
require NativeMathlib433 from "../../NativeMathlib/Mathlib433"
@[default_target]
lean_lib NSE where
  globs := #[.submodules `NSE]
