import Spine.PenultimateCubic
import Spine.EdgeUpper
import Spine.LastTriple

/-! Strict midpoint concavity for a separated pair close to 1.
This includes the penultimate adjacent triple on all grids of size at least 18. -/

namespace SteklovOdd

open Set

theorem oddCosRecip_cubic_lower {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : 7 / 9 ≤ x) :
    1001 / 8000 * Real.pi ^ 2 * (1 - x) ^ 3 ≤ 1 - oddCosRecip x := by
  have hr := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2.le)
  have he := small_sine_deficit_lower hr (penultimate_angle_le hu)
  rw [← cosine_deficit_eq, mul_pow] at he
  have h := mul_le_mul_of_nonneg_right
    (oddCosRecip_edge_upper hx (deficit_le_small hx hu)) Real.pi_pos.le
  refine le_of_mul_le_mul_right ?_ Real.pi_pos
  linarith only [he, h]

theorem cosine_midpoint_half_margin {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hu : 7 / 9 ≤ x) (hsep : 2 * (1 - z) ≤ 1 - x) :
    oddCosRecip x + oddCosRecip z + Real.pi ^ 2 * (1 - x) ^ 3 / 8000 ≤
      2 * cosineFraction ((x + z) / 2) := by
  let y := (x + z) / 2
  have huz : 7 / 9 ≤ z := by linarith only [hu, hsep]
  have ha := mul_pos Real.pi_pos (sub_pos.mpr hx.2)
  have hb := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hz.2.le)
  have hsep' : 2 * (Real.pi * (1 - z)) ≤ Real.pi * (1 - x) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsep Real.pi_pos.le
  have he : Real.pi * (1 - y) = (Real.pi * (1 - x) + Real.pi * (1 - z)) / 2 := by
    unfold y
    ring
  have hdef : 2 * (1 - cosineFraction y) + Real.pi ^ 2 * (1 - x) ^ 3 / 8000 ≤
      77 / 100 * ((1 - cosineFraction x) + (1 - cosineFraction z)) := by
    refine le_of_mul_le_mul_right ?_ Real.pi_pos
    rw [add_mul, mul_assoc, mul_assoc (77 / 100 : ℝ), add_mul, cosine_deficit_eq,
      cosine_deficit_eq, cosine_deficit_eq, he]
    rw [show Real.pi ^ 2 * (1 - x) ^ 3 / 8000 * Real.pi =
        (Real.pi * (1 - x)) ^ 3 / 8000 by ring]
    exact edge_deficit_margin ha (penultimate_angle_le hu) hb hsep'
  change oddCosRecip x + oddCosRecip z + Real.pi ^ 2 * (1 - x) ^ 3 / 8000 ≤ 2 * cosineFraction y
  linarith only [hdef,
    oddCosRecip_edge_upper hx (deficit_le_small hx hu),
    oddCosRecip_edge_upper hz (deficit_le_small hz huz)]

theorem oddCosRecip_midpoint_half_margin {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hu : 7 / 9 ≤ x) (hsep : 2 * (1 - z) ≤ 1 - x) :
    oddCosRecip x + oddCosRecip z + Real.pi ^ 2 * (1 - x) ^ 3 / 8000 ≤
      2 * oddCosRecip ((x + z) / 2) := by
  have hy : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hx.1, hz.1], by linarith only [hx.2, hz.2]⟩
  exact (cosine_midpoint_half_margin hx hz hu hsep).trans
    (mul_le_mul_of_nonneg_left (oddCosRecip_sandwich hy).1 zero_lt_two.le)

theorem oddCosRecip_midpoint_half {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hu : 7 / 9 ≤ x) (hsep : 2 * (1 - z) ≤ 1 - x) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  have hp := mul_pos (pow_pos Real.pi_pos 2) (pow_pos (sub_pos.mpr hx.2) 3)
  linarith only [oddCosRecip_midpoint_half_margin hx hz hu hsep, hp]

theorem oddCosRecip_penultimate_midpoint {n i : ℕ} (hn : 18 ≤ n) (hi : i + 4 = n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  have hx := meshPoint_interior (by omega : 0 < i) (by omega : i < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) (by omega : i + 2 < n)
  have hm : meshPoint n (i + 1) = (meshPoint n i + meshPoint n (i + 2)) / 2 := by
    simp only [meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast : (i : ℝ) + 4 = n := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun m : ℕ => (m : ℝ)) hi
  have hn' : (18 : ℝ) ≤ n := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le.mpr hn : ((18 : ℕ) : ℝ) ≤ n)
  rw [hm]
  apply oddCosRecip_midpoint_half hx hz
  · rw [meshPoint, le_div_iff₀ hp]
    linarith only [hn', hcast]
  · unfold meshPoint
    refine le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc, sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
      Nat.cast_add, Nat.cast_ofNat]
    linarith only [hcast]

theorem penultimate_matrix_witness {n i : ℕ} (hn : 18 ≤ n) (hi : i + 4 = n) :
    ∃ u : Fin (n ^ 3) → ℝ, ∀ v w : Fin (n ^ 3) → ℝ,
      matrixRatio (meshPoint n i) v + matrixRatio (meshPoint n (i + 2)) w <
        2 * matrixRatio (meshPoint n (i + 1)) u + 1 / (n : ℝ) ^ 3 := by
  have hx := meshPoint_interior (by omega : 0 < i) (by omega : i < n)
  have hy := meshPoint_interior (by omega : 0 < i + 1) (by omega : i + 1 < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) (by omega : i + 2 < n)
  have h := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
    (oddCosRecip_penultimate_midpoint hn hi).le
  rw [Nat.cast_pow] at h
  exact h

end SteklovOdd
