import Spine.EighthLeft
import Spine.EighthMiddle
import Spine.SeventhGrid

/-! All fifteen adjacent interior triples through denominator eight. -/

namespace SteklovOdd

theorem strict_grid_midpoints_through_eight {n i : ℕ} (hn : n ≤ 8) (hi : 0 < i)
    (hin : i + 2 < n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  rcases hn.lt_or_eq with h | rfl
  · exact strict_grid_midpoints_through_seven (by omega) hi hin
  by_cases hlast : i + 3 = 8
  · exact oddCosRecip_last_midpoint hi hlast
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · change oddCosRecip (meshPoint 8 1) + oddCosRecip (meshPoint 8 3) <
      2 * oddCosRecip (meshPoint 8 2)
    simp only [meshPoint, Nat.cast_one, Nat.cast_ofNat]
    exact oddCosRecip_eighths_left
  · change oddCosRecip (meshPoint 8 2) + oddCosRecip (meshPoint 8 4) <
      2 * oddCosRecip (meshPoint 8 3)
    simp only [meshPoint, Nat.cast_ofNat]
    exact oddCosRecip_eighths_second
  · change oddCosRecip (meshPoint 8 3) + oddCosRecip (meshPoint 8 5) <
      2 * oddCosRecip (meshPoint 8 4)
    simp only [meshPoint, Nat.cast_ofNat]
    exact oddCosRecip_eighths_third
  · change oddCosRecip (meshPoint 8 4) + oddCosRecip (meshPoint 8 6) <
      2 * oddCosRecip (meshPoint 8 5)
    simp only [meshPoint, Nat.cast_ofNat]
    exact oddCosRecip_eighths_fourth

theorem uniformGridPass_through_eight {n : ℕ} (hn : n ≤ 8) : UniformGridPass n := by
  intro i hi hin
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (by omega : 0 < i + 1) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have h := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
    (strict_grid_midpoints_through_eight hn hi hin).le
  rw [Nat.cast_pow] at h
  exact h

theorem gridPass_through_eight {n : ℕ} (hn : n ≤ 8) : GridPass n :=
  (uniformGridPass_through_eight hn).gridPass

end SteklovOdd
