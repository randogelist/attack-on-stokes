import Spine.EndpointChord
import Spine.WideMidpoint

/-! The last adjacent triple is strictly concave at every grid scale.
The remaining tests involve no fraction larger than (n−2)/n. -/

namespace SteklovOdd

open Set

theorem oddCosRecip_last_midpoint {n i : ℕ} (hi : 0 < i) (hn : i + 3 = n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  have hx := meshPoint_interior hi (by omega : i < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) (by omega : i + 2 < n)
  have hm : meshPoint n (i + 1) = (meshPoint n i + meshPoint n (i + 2)) / 2 := by
    simp only [meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hm]
  rcases (show 1 ≤ i from hi).eq_or_lt with h | h
  · have hi' : i = 1 := by omega
    have hn' : n = 4 := by omega
    subst i
    subst n
    apply oddCosRecip_wide_midpoint hx hz
    · simp only [meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith
    · simp only [meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : (i : ℝ) + 3 = n := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun m : ℕ => (m : ℝ)) hn
  have hi' : (2 : ℝ) ≤ i := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le.mpr (by omega : 2 ≤ i) :
      ((2 : ℕ) : ℝ) ≤ i)
  apply oddCosRecip_midpoint_third hx hz
  · rw [meshPoint, le_div_iff₀ hp]
    linarith only [hi', hcast]
  · unfold meshPoint
    refine le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
      Nat.cast_add, Nat.cast_ofNat]
    linarith only [hcast]

/-- Every last triple has a common middle witness even if the global
concavity of the profile is left open. -/
theorem last_matrix_witness {n i : ℕ} (hi : 0 < i) (hn : i + 3 = n) :
    ∃ u : Fin (n ^ 3) → ℝ, ∀ v w : Fin (n ^ 3) → ℝ,
      matrixRatio (meshPoint n i) v + matrixRatio (meshPoint n (i + 2)) w <
        2 * matrixRatio (meshPoint n (i + 1)) u + 1 / (n : ℝ) ^ 3 := by
  have hx := meshPoint_interior hi (by omega : i < n)
  have hy := meshPoint_interior (by omega : 0 < i + 1) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) (by omega : i + 2 < n)
  have h := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
    (oddCosRecip_last_midpoint hi hn).le
  rw [Nat.cast_pow] at h
  exact h

def RemainingGrid (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i + 3 < n →
    MatrixWitness (n ^ 3) (meshPoint n i) (meshPoint n (i + 1))
      (meshPoint n (i + 2)) (1 / (n : ℝ) ^ 3)

theorem gridPass_iff_remaining (n : ℕ) : GridPass n ↔ RemainingGrid n := by
  constructor
  · exact fun h i hi hin => h i hi (by omega)
  · intro h i hi hin
    by_cases hlast : i + 3 = n
    · obtain ⟨u, hu⟩ := last_matrix_witness hi hlast
      exact fun v w => ⟨u, hu v w⟩
    · exact h i hi (by omega)

/-- On each chosen scale only i = 1,...,n−4 remain. -/
theorem oddCosRecip_concave_iff_remaining :
    ConcaveOn ℝ (Ioo 0 1) oddCosRecip ↔ ∀ M : ℕ, ∃ n ≥ M, RemainingGrid n := by
  simp only [oddCosRecip_concave_iff_cofinal_grid, gridPass_iff_remaining]

end SteklovOdd
