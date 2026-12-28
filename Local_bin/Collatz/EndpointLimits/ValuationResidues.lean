import AdaptiveSyracuse

namespace AdaptiveEndpoint

/-- Every positive power of two admits a positive odd representative whose
    image under `a ↦ 3 * a + 1` is divisible by that power. -/
theorem exists_odd_residue_pow_two_dvd_three_mul_add_one
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2 ^ r ∧ a % 2 = 1 ∧ 2 ^ r ∣ 3 * a + 1 := by
  revert hr
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
      intro hr
      by_cases hr0 : r = 0
      · subst r
        exact ⟨1, by decide, by decide, by decide, by decide⟩
      · have hr1 : 1 ≤ r := by omega
        obtain ⟨a, hapos, hale, haodd, b, hb⟩ := ih hr1
        have hpeven : (2 ^ r) % 2 = 0 := by
          cases r with
          | zero => omega
          | succ t => simp [pow_succ, Nat.mul_mod]
        by_cases hbeven : b % 2 = 0
        · have hbdiv : b = 2 * (b / 2) := by omega
          refine ⟨a, hapos, ?_, haodd, b / 2, ?_⟩
          · rw [pow_succ]
            omega
          · calc
              3 * a + 1 = 2 ^ r * b := hb
              _ = 2 ^ r * (2 * (b / 2)) :=
                congrArg (fun n : ℕ => 2 ^ r * n) hbdiv
              _ = 2 ^ (r + 1) * (b / 2) := by rw [pow_succ]; ring
        · have hbodd : b % 2 = 1 := by omega
          have hbdiv : b + 3 = 2 * ((b + 3) / 2) := by omega
          refine ⟨a + 2 ^ r, ?_, ?_, ?_, (b + 3) / 2, ?_⟩
          · omega
          · rw [pow_succ]
            omega
          · omega
          · calc
              3 * (a + 2 ^ r) + 1 = (3 * a + 1) + 3 * 2 ^ r := by ring
              _ = 2 ^ r * b + 3 * 2 ^ r := by rw [hb]
              _ = 2 ^ r * (b + 3) := by ring
              _ = 2 ^ r * (2 * ((b + 3) / 2)) :=
                congrArg (fun n : ℕ => 2 ^ r * n) hbdiv
              _ = 2 ^ (r + 1) * ((b + 3) / 2) := by rw [pow_succ]; ring

end AdaptiveEndpoint
