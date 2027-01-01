import CollatzDeltaOne.FrozenReduction.Spine.Fast

/-!
Native 4.33 intermediate check. The unqualified FrozenReduction.main
declaration remains in the primary package with its external proof.
-/
namespace CollatzDeltaOne.FrozenReduction.Prefix
open CollatzDeltaOne.PrimeTransfer.Prices.Intervals
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem positive : ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 :=
  Project.positive_density

/-- Same strict numerical conclusion as r1, with the input shown. -/
theorem of_fast_count (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n) :
    ∃ δ : ℝ, HasDensity δ ∧
      (1 : ℝ) / 2^52860 < (5105969167145296222076024 : ℝ) / 10^15937 ∧
      (5105969167145296222076024 : ℝ) / 10^15937 < δ ∧ δ ≤ 1 :=
  Project.of_interval (Project.interval_of_fast_count hf)

theorem all_cutoffs (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n)
    (n : ℕ) (hn : 1 ≤ n) : 3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) (Project.interval_of_fast_count hf) n hn

/-- The factor three admits p = 52861 with strict slack. -/
theorem of_cofinal
    (hc : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 6*n ≤ 2^52861 * D (6*n)) :
    Frozen := by
  obtain ⟨δ, hd, _, hu⟩ := positive
  have h := Project.cofinal_floor (p := 52861) hd hc
  exact ⟨δ, hd, dyadic_lt_frozen, frozen_lt_cofinal.trans_le h, hu⟩

end CollatzDeltaOne.FrozenReduction.Prefix
