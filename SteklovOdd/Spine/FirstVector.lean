import Spine.Penultimate

/-! A single explicit middle vector works with zero tolerance,
independently of the dimensions of the two outer vectors. -/

namespace SteklovOdd

open Set

noncomputable def firstVector (N : ℕ) (i : Fin N) : ℝ :=
  (Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ) i.val

theorem matrixRatio_firstVector {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    matrixRatio t (firstVector N) = cosineFraction t := by
  have hs : (Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ).support ⊆ Finset.range N := by
    simpa using hN
  unfold firstVector
  rw [← bandRatio_eq_matrixRatio ht hs, bandRatio, cosine_single_mass ht,
    cosine_single_energy, div_eq_iff Real.pi_pos.ne', first_scaled]

theorem half_midpoint_firstVector {N L R : ℕ} (hN : 0 < N) {x z : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hu : 7 / 9 ≤ x) (hsep : 2 * (1 - z) ≤ 1 - x)
    (v : Fin L → ℝ) (w : Fin R → ℝ) :
    matrixRatio x v + matrixRatio z w <
      2 * matrixRatio ((x + z) / 2) (firstVector N) := by
  have hy : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hx.1, hz.1], by linarith only [hx.2, hz.2]⟩
  rw [matrixRatio_firstVector hN hy]
  have hv := (matrixRatio_le_matrixProfile hx v).trans (matrixProfile_le_recip L hx)
  have hw := (matrixRatio_le_matrixProfile hz w).trans (matrixProfile_le_recip R hz)
  have hp := mul_pos (pow_pos Real.pi_pos 2) (pow_pos (sub_pos.mpr hx.2) 3)
  linarith only [cosine_midpoint_half_margin hx hz hu hsep, hv, hw, hp]

end SteklovOdd
