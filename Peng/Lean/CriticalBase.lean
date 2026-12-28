import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import PengCore
noncomputable section
namespace Peng.Critical
open Finset

def cr (a : ℕ) : ℝ := (a : ℝ) ^ (1 / 3 : ℝ)
def Q (a b : ℕ) : ℝ := 1 / (cr a ^ 5 * cr b)
def K (a b : ℕ) : ℝ := ((a:ℝ)^2 + (a:ℝ) * b + (b:ℝ)^2) /
    (cr a ^ 5 * cr b ^ 5 * cr (a+b) ^ 2)
def T (a b : ℕ) : ℝ := K a b - Q a b - Q b a

theorem cr_pos {a : ℕ} (ha : 1 ≤ a) : 0 < cr a :=
  Real.rpow_pos_of_pos (by positivity) _
theorem cr_cube (a : ℕ) : cr a ^ 3 = (a:ℝ) := by
  unfold cr
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end Peng.Critical
