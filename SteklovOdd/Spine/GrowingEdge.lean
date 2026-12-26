import Spine.EdgeRates
import Spine.GridSecants
import Spine.FirstVector

/-! A uniform region of strict comparisons reaching closer to the diagonal
as the two fractions approach one. -/

namespace SteklovOdd

open Set

private theorem edge_power_algebra {s h : ℝ} (hh : 0 < h) (hs : 2 * h < s)
    (hp : s ^ 5 ≤ h ^ 4) :
    Real.sqrt s ≤ 1 / 2 ∧
    2 * (s - h) ^ 3 < (1 - 3 * Real.sqrt s) * (s ^ 3 + (s - 2 * h) ^ 3) := by
  have hs₀ : 0 < s := by linarith only [hh, hs]
  have hr := Real.sqrt_pos.mpr hs₀
  have hsq := Real.sq_sqrt hs₀.le
  have ha : Real.sqrt s * s ^ 2 ≤ h ^ 2 := by
    by_contra! hgt
    have hlt := mul_pos (sub_pos.mpr hgt) (add_pos (mul_pos hr (pow_pos hs₀ 2)) (pow_pos hh 2))
    linarith only [hlt, hp, congrArg (fun u : ℝ => u * s ^ 4) hsq]
  have hb : (2 * h) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (mul_pos zero_lt_two hh).le hs.le 2
  constructor
  · refine le_of_mul_le_mul_right ?_ (pow_pos hs₀ 2)
    linarith only [ha, hb, sq_nonneg h]
  have hc : Real.sqrt s * ((s - h) ^ 2 + 3 * h ^ 2) < h ^ 2 := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hr) ha
    linarith only [mul_pos hh (sub_pos.mpr hs)]
  have hd : 0 < s - h := by linarith only [hs, hh]
  linarith only [mul_pos hd (sub_pos.mpr hc)]

/-- A fourth-power test on the half-width. No fixed separation ratio
between the endpoint distances is required. -/
theorem cosine_power_midpoint {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hxz : x < z) (hp : (1 - x) ^ 5 ≤ ((z - x) / 2) ^ 4) :
    oddCosRecip x + oddCosRecip z < 2 * cosineFraction ((x + z) / 2) := by
  have hy : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hx.1, hz.1], by linarith only [hx.2, hz.2]⟩
  have hs := Real.sq_sqrt (sub_nonneg.mpr hx.2.le)
  obtain ⟨hu, h⟩ := edge_power_algebra (s := 1 - x) (h := (z - x) / 2)
    (by linarith only [hxz]) (by linarith only [hz.2]) hp
  rw [show 1 - x - (z - x) / 2 = 1 - (x + z) / 2 by ring,
      show 1 - x - 2 * ((z - x) / 2) = 1 - z by ring] at h
  have hl := oddCosRecip_cubic_rate hx (Real.sqrt_nonneg _) hu hs.ge
  have hr := oddCosRecip_cubic_rate hz (Real.sqrt_nonneg _) hu (by linarith only [hs, hxz])
  have hc : 0 < Real.pi ^ 2 / 6 := div_pos (pow_pos Real.pi_pos 2) (by norm_num)
  linarith only [hl, hr, cosineFraction_deficit_cubic hy, mul_lt_mul_of_pos_left h hc]

theorem oddCosRecip_power_midpoint {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hxz : x < z) (hp : (1 - x) ^ 5 ≤ ((z - x) / 2) ^ 4) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  have hy : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hx.1, hz.1], by linarith only [hx.2, hz.2]⟩
  exact (cosine_power_midpoint hx hz hxz hp).trans_le
    (mul_le_mul_of_nonneg_left (oddCosRecip_sandwich hy).1 zero_lt_two.le)

theorem power_midpoint_firstVector {N L R : ℕ} (hN : 0 < N) {x z : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hxz : x < z) (hp : (1 - x) ^ 5 ≤ ((z - x) / 2) ^ 4)
    (v : Fin L → ℝ) (w : Fin R → ℝ) :
    matrixRatio x v + matrixRatio z w <
      2 * matrixRatio ((x + z) / 2) (firstVector N) := by
  have hy : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hx.1, hz.1], by linarith only [hx.2, hz.2]⟩
  rw [matrixRatio_firstVector hN hy]
  have hv := (matrixRatio_le_matrixProfile hx v).trans (matrixProfile_le_recip L hx)
  have hw := (matrixRatio_le_matrixProfile hz w).trans (matrixProfile_le_recip R hz)
  exact (add_le_add hv hw).trans_lt (cosine_power_midpoint hx hz hxz hp)

theorem oddCosRecip_growing_midpoint {n i : ℕ} (hi : 0 < i)
    (hin : i + 2 < n) (hk : (n - i) ^ 5 ≤ n) :
    oddCosRecip (meshPoint n i) + oddCosRecip (meshPoint n (i + 2)) <
      2 * oddCosRecip (meshPoint n (i + 1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx := meshPoint_interior hi (by omega : i < n)
  have hz := meshPoint_interior (by omega : 0 < i + 2) hin
  have hm : meshPoint n (i + 1) = (meshPoint n i + meshPoint n (i + 2)) / 2 := by
    simp only [meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hw : (meshPoint n (i + 2) - meshPoint n i) / 2 = 1 / (n : ℝ) := by
    simp only [meshPoint, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hxz : meshPoint n i < meshPoint n (i + 2) := by
    linarith only [hw, one_div_pos.mpr hn]
  rw [hm]
  apply oddCosRecip_power_midpoint hx hz hxz
  have he : 1 - meshPoint n i = ((n - i : ℕ) : ℝ) / n := by
    rw [meshPoint, Nat.cast_sub (by omega : i ≤ n), sub_div, div_self hn.ne']
  have hk' : ((n - i : ℕ) : ℝ) ^ 5 ≤ n := by
    simpa only [Nat.cast_pow] using (Nat.cast_le.mpr hk : (((n - i) ^ 5 : ℕ) : ℝ) ≤ n)
  rw [he, hw, div_pow, div_pow, one_pow, div_le_div_iff₀ (pow_pos hn _) (pow_pos hn _)]
  linarith only [mul_le_mul_of_nonneg_right hk' (pow_pos hn 4).le]

end SteklovOdd
