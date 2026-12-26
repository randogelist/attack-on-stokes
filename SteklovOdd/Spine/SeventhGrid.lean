import Spine.SmallGrids
import Spine.SeventhLeft
import Spine.SeventhPair

/-! Strict comparison for all ten adjacent interior triples with
denominators four through seven. -/

namespace SteklovOdd

theorem strict_grid_midpoints_through_seven {n i : ℕ} (hn : n ≤ 7) (hi : 0 < i)
    (hin : i + 2 < n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  rcases hn.lt_or_eq with h | rfl
  · exact strict_grid_midpoints_small (by omega) hi hin
  by_cases hlast : i + 3 = 7
  · exact oddCosRecip_last_midpoint hi hlast
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · change oddCosRecip (meshPoint 7 1) + oddCosRecip (meshPoint 7 3) <
      2 * oddCosRecip (meshPoint 7 2)
    simp only [meshPoint, Nat.cast_one, Nat.cast_ofNat]
    exact oddCosRecip_sevenths_left
  · change oddCosRecip (meshPoint 7 2) + oddCosRecip (meshPoint 7 4) <
      2 * oddCosRecip (meshPoint 7 3)
    simp only [meshPoint, Nat.cast_ofNat]
    exact oddCosRecip_sevenths_second
  · change oddCosRecip (meshPoint 7 3) + oddCosRecip (meshPoint 7 5) <
      2 * oddCosRecip (meshPoint 7 4)
    simp only [meshPoint, Nat.cast_ofNat]
    exact oddCosRecip_sevenths_third

theorem uniformGridPass_through_seven {n : ℕ} (hn : n ≤ 7) : UniformGridPass n := by
  intro i hi hin
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (by omega : 0 < i + 1) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have h := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
    (strict_grid_midpoints_through_seven hn hi hin).le
  rw [Nat.cast_pow] at h
  exact h

theorem gridPass_through_seven {n : ℕ} (hn : n ≤ 7) : GridPass n :=
  (uniformGridPass_through_seven hn).gridPass

end SteklovOdd
