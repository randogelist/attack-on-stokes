import CollatzDeltaOne.AveragedPrefixes.Project
import CollatzDeltaOne.Positive.Windows.Adaptive.Density
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer

/-!
Native 4.33 intermediate check for AveragedPrefixes r1.
The progression theorem for all moduli and the unrounded interval
estimate are separate inputs to of_inputs. Neither is used in
positive_defect. The 4.35 main declaration remains in its own package.
-/
namespace CollatzDeltaOne.AveragedPrefixes.Prefix
open Filter Topology
open CollatzDeltaOne.PrimeTransfer.Prices.Intervals
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- The project counts first hits with both deadlines. Dropping the
deadlines gives eventual hits in exactly the strict interval used in r1. -/
theorem fast_le_band (n : ℕ) : D n ≤ (band n).card := by
  unfold D fast band
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, h3, ho, t, _, ht, _⟩ := Finset.mem_filter.mp hx
  have he : CollatzDensity.C = step := rfl
  rw [he] at ht
  exact Finset.mem_filter.mpr ⟨hx, h3, ho, t, ht⟩

theorem band_of_fast_count
    (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n) : IntervalBound (2^38053) := by
  intro n hn
  exact (hf n hn).trans (Nat.mul_le_mul_left _ (fast_le_band n))

/-- The conclusion agrees with r1 main. Both external inputs are visible. -/
theorem of_inputs (hap : ∃ δ : ℝ, AllProgressions δ)
    (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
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
  obtain ⟨δ, ha⟩ := hap
  have hd := inclusive ha
  exact ⟨δ, hd, ha, of_interval (band_of_fast_count hf) hd⟩

/-- Native subresult using only the ordinary density from the project.
The parity identity supplies the progression with step 3 and offset 2. -/
theorem positive_defect :
    ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 ∧
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.natural_density
  have hd : HasDensity δ := by
    simpa only [HasDensity, Project.count_eq_prefix] using ht
  have hp : 0 < δ :=
    lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0 : ℝ) < 10) _)) hl
  have hr := ap32_limit hd
  have hc : Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) :=
    defect_tendsto (a := fun n => (count n : ℝ) / n)
      (r := fun n => (apCount 3 2 n : ℝ) / n) hd hr
  have he : δ^2 * (1-δ) = 0 ↔ δ = 1 := by
    constructor
    · intro hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne'))).symm
    · intro h
      rw [h, sub_self, mul_zero]
  exact ⟨δ, hd, hp, hu, hr, hc, he, zero_limit_iff hc he⟩

end CollatzDeltaOne.AveragedPrefixes.Prefix
