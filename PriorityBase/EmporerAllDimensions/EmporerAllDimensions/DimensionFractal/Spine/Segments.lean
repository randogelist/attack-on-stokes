import EmporerAllDimensions.DimensionFractal.Spine.Spectrum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Counts and scale series for the prescribed segment family

The counting rule assigns two segments of relative length one third to each
occupied joint cell. At depth r an assignment from depth k < r contributes
3^(r-1-k) pieces per segment. The statements below concern this rule only.
Identifying the assignments with a disjoint geometric difference of closed
sets is a separate assertion.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

open Finset

def earlierSegments (r : ℕ) : ℕ :=
  ∑ k ∈ range r, 2 * cells J k * 3 ^ (r - 1 - k)

/-- Refinement triples each earlier contribution and adds two per new cell. -/
theorem earlierSegments_succ (r : ℕ) :
    earlierSegments (r + 1) = 3 * earlierSegments r + 2 * 5 ^ r := by
  unfold earlierSegments
  rw [sum_range_succ, Finset.mul_sum]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro k hk
    have hkr : k < r := mem_range.mp hk
    have he : r + 1 - 1 - k = (r - 1 - k) + 1 := by omega
    rw [he, pow_succ]
    ring
  · rw [J_cells r, show r + 1 - 1 - r = 0 by omega, pow_zero, mul_one]

/-- Exact balance at every depth, including the empty sum at zero. -/
theorem earlierSegments_balance (r : ℕ) :
    earlierSegments r + 3 ^ r = 5 ^ r := by
  induction r with
  | zero => simp [earlierSegments]
  | succ r ih =>
    calc
      earlierSegments (r + 1) + 3 ^ (r + 1) =
          3 * (earlierSegments r + 3 ^ r) + 2 * 5 ^ r := by
        rw [earlierSegments_succ, pow_succ]
        ring
      _ = 5 ^ (r + 1) := by
        rw [ih, pow_succ]
        ring

/-- The length series counts the original assignments at their own scales. -/
theorem segment_series (s : ℂ) (hs : ‖5 * scaleFactor s‖ < 1) :
    HasSum (fun k : ℕ => 2 * (cells J k : ℂ) * scaleFactor s ^ (k + 1))
      (2 * scaleFactor s / denominator s) := by
  have he : (fun k : ℕ => 2 * (cells J k : ℂ) * scaleFactor s ^ (k + 1)) =
      (fun k : ℕ => 2 * scaleFactor s * ((cells J k : ℂ) * scaleFactor s ^ k)) := by
    funext k
    rw [pow_succ]
    ring
  rw [he, div_eq_mul_inv]
  exact (grid_series s hs).mul_left (2 * scaleFactor s)

end EmporerAllDimensions.DimensionFractal
