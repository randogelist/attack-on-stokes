import FRONTIER_WITNESS.Spine.Grid
import PrimeRootDecomposition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The arithmetic predicates use the project's odd-prime predecessor domain.
Coordinates are measured in units of log 2, starting at log X. -/
noncomputable section
namespace FrontierWitness

def good (q r : ℕ) : Prop :=
  PrimeSeedAdmissibility.IsPrimeRoot r ∧ r ≡ 1 [MOD q] ∧
  (r : ℝ) * Real.sqrt (Real.log r) < (PrimeSeedAdmissibility.primeStep r : ℝ)

end FrontierWitness
end
