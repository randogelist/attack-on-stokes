import FRONTIER3.Spine.Prefix

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! A concrete failed level. No unbounded-success conclusion follows from it. -/

theorem h_two : h 2 = 7/6 := by
  have step (n : ℕ) : Hn (n+1) = Hn n + 1 / ((n : ℚ)+1) :=
    Finset.sum_range_succ (fun i : ℕ => (1 : ℚ) / ((i : ℚ)+1)) n
  change 2 * (Hn 4 - Hn 2) = 7/6
  have h4 : Hn 4 = Hn 3 + 1 / (((3 : ℕ) : ℚ)+1) := step 3
  have h3 : Hn 3 = Hn 2 + 1 / (((2 : ℕ) : ℚ)+1) := step 2
  rw [h4, h3]
  push_cast
  ring

theorem first_coeff (d : ℕ → ℤ) (hd : LocalLaw d) :
    coeff (U d) 1 1 = -3745/2304 := by
  have p1 : primes 1 = ∅ := by decide
  have p2 : primes 2 = {2,3} := by decide
  have u1 : U d 1 = 0 := by norm_num [U, T, e, p1]
  have u2 : U d 2 = 1 := by norm_num [U, T, e, p2, hd.1, hd.2.1]
  have cell : Finset.Icc 2 (2^1 : ℕ) = {2} := by decide
  unfold coeff
  rw [cell, Finset.sum_singleton, u2, show (2 : ℕ)-1 = 1 by decide, u1, h_two]
  norm_num [K,pole]

theorem first_score : score 1 = (3745/2304 : ℚ)^2 := by
  unfold score energy
  rw [show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton, first_coeff cubic cubicLaw]
  norm_num

theorem first_fails : (1 : ℚ) * Hn 1 < score 1 := by
  rw [first_score]
  norm_num [Hn, Finset.sum_range_one]

theorem no_block_from_one (N : ℕ) : checkPrefix score 1 N = false := by
  by_cases h : checkPrefix score 1 N = true
  · have hn := ((checkPrefix_iff score 1 N).mp h).2.1
    have hu := through_of_check (A := score) (energy_mono (coeff (U cubic) 1)) h 1 le_rfl hn
    have hbound : score 1 ≤ (1 : ℚ) * Hn 1 := by simpa only [Nat.cast_one] using hu
    exact (not_lt_of_ge hbound first_fails).elim
  · cases hval : checkPrefix score 1 N with
    | false => rfl
    | true => exact (h hval).elim

end FRONTIER3
end
