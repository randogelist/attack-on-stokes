import Spine.FifthPair
import Spine.SixthPair
import Spine.LastTriple

namespace SteklovOdd

/-- Through denominator six, only three adjacent triples are not last triples. -/
theorem strict_grid_midpoints_small {n i : ℕ} (hn : n ≤ 6) (hi : 0 < i)
    (hin : i + 2 < n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  by_cases hlast : i + 3 = n
  · exact oddCosRecip_last_midpoint hi hlast
  have hc : (n = 5 ∧ i = 1) ∨ (n = 6 ∧ i = 1) ∨ (n = 6 ∧ i = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change oddCosRecip (meshPoint 5 1) + oddCosRecip (meshPoint 5 3) <
      2 * oddCosRecip (meshPoint 5 2)
    simp only [meshPoint, Nat.cast_one, Nat.cast_ofNat]
    exact oddCosRecip_fifths
  · change oddCosRecip (meshPoint 6 1) + oddCosRecip (meshPoint 6 3) <
      2 * oddCosRecip (meshPoint 6 2)
    simp only [meshPoint, Nat.cast_one, Nat.cast_ofNat]
    rw [show (3 : ℝ) / 6 = 1 / 2 by ring, show (2 : ℝ) / 6 = 1 / 3 by ring]
    exact oddCosRecip_sixths_left
  · change oddCosRecip (meshPoint 6 2) + oddCosRecip (meshPoint 6 4) <
      2 * oddCosRecip (meshPoint 6 3)
    simp only [meshPoint, Nat.cast_ofNat]
    rw [show (2 : ℝ) / 6 = 1 / 3 by ring, show (4 : ℝ) / 6 = 2 / 3 by ring,
      show (3 : ℝ) / 6 = 1 / 2 by ring]
    exact oddCosRecip_sixths_middle

theorem uniformGridPass_through_six {n : ℕ} (hn : n ≤ 6) : UniformGridPass n := by
  intro i hi hin
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (by omega : 0 < i + 1) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have h := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
    (strict_grid_midpoints_small hn hi hin).le
  rw [Nat.cast_pow] at h
  exact h

theorem gridPass_through_six {n : ℕ} (hn : n ≤ 6) : GridPass n :=
  (uniformGridPass_through_six hn).gridPass

end SteklovOdd
