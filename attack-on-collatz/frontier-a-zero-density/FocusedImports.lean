import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
Focused arithmetic, harmonic-analysis and tactic imports for the direct-basin
package. This module replaces the three whole-library entry points. It adds
no mathematical declaration. Native validation of this import set is performed
by run.cmd, using only the user's existing cache.
-/
