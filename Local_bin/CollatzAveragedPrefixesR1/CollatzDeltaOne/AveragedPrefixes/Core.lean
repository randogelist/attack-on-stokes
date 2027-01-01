import CollatzDeltaOne.AveragedPrefixes.Spine.Parity
import CollatzDeltaOne.AveragedPrefixes.Spine.Defect
import CollatzDeltaOne.AveragedPrefixes.Spine.Arithmetic

/-! Ordinary density and interval input, isolated from the upstream imports. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem zero_limit_iff {d : ℕ → ℝ} {δ : ℝ}
    (ht : Tendsto d atTop (𝓝 (δ^2*(1-δ))))
    (he : δ^2*(1-δ) = 0 ↔ δ = 1) :
    Tendsto d atTop (𝓝 0) ↔ δ = 1 := by
  constructor
  · intro h
    exact he.mp (tendsto_nhds_unique ht h)
  · intro h
    rw [he.mpr h] at ht
    exact ht

theorem of_interval {δ : ℝ} (hi : IntervalBound (2^38053)) (hd : HasDensity δ) :
    δ ≤ 1 ∧
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (5684690861546113563420720 : ℝ) / 10^14243 < δ ∧
    (1 : ℝ) / 2^47232 < δ ∧
    (∀ n : ℕ, 1 ≤ n → 3*(n+1) ≤ 2^38053 * count n) ∧
    (∀ n : ℕ, 1 ≤ n → 3*n+2 ≤ 2^38053 * apCount 3 2 n) ∧
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    9 * (1-δ) ≤ (2 : ℝ)^76106 * (δ^2 * (1-δ)) ∧
    (0 ≤ 1-δ ∧ 1-δ ≤ (2 : ℝ)^94464 * (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  have hk : 9 ≤ (2 : ℕ)^38053 := by decide +kernel
  have hu := density_le_one hd
  have hf : (3 : ℝ)/2^38053 ≤ δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using density_floor hk hi hd
  have hm := defect_floor_mul hf
  have hl := r5_decimal_lt_interval.trans_le hf
  have hp := ap32_limit hd
  have ht : Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) :=
    defect_tendsto (a := fun n => (count n : ℝ) / n)
      (r := fun n => (apCount 3 2 n : ℝ) / n) hd hp
  have he := defect_zero_iff hm hu
  exact ⟨hu, hf, hl, r5_binary_lt_decimal.trans hl,
    finite_all hk hi, progression_cutoff hk hi, hp, ht,
    sharp_defect_bound hm hu, defect_bound hm hu, he, zero_limit_iff ht he⟩

end CollatzDeltaOne.AveragedPrefixes
