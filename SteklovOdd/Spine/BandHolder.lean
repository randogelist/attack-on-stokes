import Spine.BandEndpoints
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A uniform square-root modulus for the reciprocal profile. -/

namespace SteklovOdd

/-- Rounding the cutoff down costs no extra factor. The correction
from the first omitted odd frequency compensates for the rounding. -/
private theorem band_cutoff_sqrt {r : ℝ} (hr : 0 < r) (hs : 2 * r ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ 2 * (N : ℝ) * r ^ 2 + 1 / (2 * (N : ℝ) + 1) ≤ 2 * r := by
  have hp := mul_pos zero_lt_two hr
  let N := ⌊1 / (2 * r)⌋₊
  have hq : 1 ≤ 1 / (2 * r) := (le_div_iff₀ hp).mpr (by rw [one_mul]; exact hs)
  have hN : 0 < N := Nat.floor_pos.mpr hq
  have hl : (N : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (one_div_pos.mpr hp).le
  have hu : 1 / (2 * r) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  let m := 2 * (N : ℝ)
  have hm : 0 < m := mul_pos zero_lt_two (Nat.cast_pos.mpr hN)
  have ha : m * r ≤ 1 := by
    unfold m
    linarith only [(le_div_iff₀ hp).mp hl]
  have hb : 1 ≤ (m + 2) * r := by
    unfold m
    linarith only [(div_lt_iff₀ hp).mp hu]
  have h : 1 / (m + 1) ≤ 2 * r - m * r ^ 2 := by
    apply (div_le_iff₀ (add_pos hm one_pos)).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg hm.le (sq_nonneg r)]
  refine ⟨N, hN, ?_⟩
  change m * r ^ 2 + 1 / (m + 1) ≤ 2 * r
  linarith only [h]

/-- The reciprocal profile is Hölder continuous with exponent 1/2
and constant 2 on the entire closed interval. -/
theorem oddCosRecip_sqrt_bound {α β : ℝ}
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) :
    |oddCosRecip β - oddCosRecip α| ≤ 2 * Real.sqrt |β - α| := by
  by_cases he : β = α
  · simp [he]
  have hp : 0 < Real.sqrt |β - α| := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he))
  rcases le_total (2 * Real.sqrt |β - α|) 1 with hs | hs
  · obtain ⟨N, hN, h⟩ := band_cutoff_sqrt hp hs
    rw [Real.sq_sqrt (abs_nonneg _)] at h
    exact (oddCosRecip_modulus_closed hN ha hb).trans h
  · have bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
        0 ≤ oddCosRecip x ∧ oddCosRecip x ≤ 1 := by
      have hl := oddCosRecip_monotone ⟨le_rfl, zero_le_one⟩ hx hx.1
      have hu := oddCosRecip_monotone hx ⟨zero_le_one, le_rfl⟩ hx.2
      rw [oddCosRecip_zero] at hl
      rw [oddCosRecip_one] at hu
      exact ⟨hl, hu⟩
    obtain ⟨ha₀, ha₁⟩ := bounds ha
    obtain ⟨hb₀, hb₁⟩ := bounds hb
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) hs
    · linarith only [ha₁, hb₀]
    · linarith only [hb₁, ha₀]

end SteklovOdd
