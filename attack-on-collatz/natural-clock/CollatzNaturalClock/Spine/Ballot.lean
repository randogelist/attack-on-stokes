import CollatzNaturalClock.Spine.Defs

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- At the natural clock the two exponent comparisons have the same cutoff. -/
private theorem ballot_of_clock {n u i r : ℕ}
    (hsize : 3 ^ r * n ≤ 2 ^ i * u)
    (hclock : 4 ^ (i + r) * u ^ 3 < 3 ^ (i + r) * n ^ 3) :
    2 * r < i := by
  by_contra! h
  have h₂ : (2 : ℕ) ^ (i * 3) ≤ 4 ^ (i + r) := by
    calc
      _ ≤ 2 ^ (2 * (i + r)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 ^ (i + r) := pow_mul (2 : ℕ) 2 (i + r)
  have h₃ : (3 : ℕ) ^ (i + r) ≤ 3 ^ (r * 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hle : (2 ^ i : ℕ) ^ 3 * (3 ^ (i + r) * n ^ 3) ≤
      (2 ^ i) ^ 3 * (4 ^ (i + r) * u ^ 3) := by
    calc
      _ = 2 ^ (i * 3) * 3 ^ (i + r) * n ^ 3 := by
        rw [mul_assoc, pow_mul]
      _ ≤ 4 ^ (i + r) * 3 ^ (r * 3) * n ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h₂ h₃)
      _ = 4 ^ (i + r) * (3 ^ r * n) ^ 3 := by
        rw [mul_assoc, pow_mul, mul_pow]
      _ ≤ 4 ^ (i + r) * (2 ^ i * u) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 3)
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hclock (by positivity))

private theorem ballot_step_size (x : ℕ) :
    3 ^ (x % 2) * x ≤ 2 * shortcut x := by
  by_cases he : x % 2 = 0
  · rw [shortcut, if_pos he, he, pow_zero, one_mul]
    omega
  · have ho : x % 2 = 1 := by omega
    rw [shortcut, if_neg he, ho, pow_one]
    omega

/-- Keeping the odd multiplier and discarding the positive offsets. -/
private theorem ballot_site_size (n i : ℕ) :
    3 ^ oddCount n i * n ≤ 2 ^ i * site n i := by
  induction i with
  | zero => simp [oddCount, site]
  | succ i ih =>
    rw [oddCount, pow_add, pow_succ (2 : ℕ) i,
      show site n (i+1) = shortcut (site n i) by rfl]
    calc
      _ = 3 ^ (site n i % 2) * (3 ^ oddCount n i * n) := by ac_rfl
      _ ≤ 3 ^ (site n i % 2) * (2 ^ i * site n i) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ i * (3 ^ (site n i % 2) * site n i) := by ac_rfl
      _ ≤ 2 ^ i * (2 * shortcut (site n i)) :=
        Nat.mul_le_mul_left _ (ballot_step_size _)
      _ = _ := by rw [mul_assoc]

/-- At every proper prefix the shortcut site exceeds one. An odd
    departure cannot land at one on its skipped ordinary step either. -/
private theorem ballot_prefix {n t i : ℕ} (ht : ord n t = 1) (hi : 2 ^ i ≤ n) :
    i + oddCount n i ≤ t ∧ ord n (i + oddCount n i) = site n i := by
  induction i with
  | zero => simp [oddCount, ord, site]
  | succ i ih =>
    rw [pow_succ] at hi
    obtain ⟨hle, heq⟩ := ih (by omega)
    have hne : site n i ≠ 1 := by
      intro he
      have hs := ballot_site_size n i
      rw [he, mul_one] at hs
      have hn : n ≤ 3 ^ oddCount n i * n := by
        calc
          n = 1 * n := (one_mul n).symm
          _ ≤ _ := Nat.mul_le_mul_right _ (show 0 < (3 : ℕ) ^ oddCount n i by positivity)
      have hp : (0 : ℕ) < 2 ^ i := by positivity
      omega
    have hlt : i + oddCount n i < t := by
      apply lt_of_le_of_ne hle
      intro he
      rw [he, ht] at heq
      exact hne heq.symm
    by_cases he : site n i % 2 = 0
    · rw [oddCount, he, add_zero, show i + 1 + oddCount n i = i + oddCount n i + 1 by omega]
      refine ⟨hlt, ?_⟩
      rw [ord, heq, show site n (i+1) = shortcut (site n i) by rfl,
        shortcut, if_pos he, step, if_pos he]
    · have ho : site n i % 2 = 1 := by omega
      have hspike : ord n (i + oddCount n i + 1) = 3 * site n i + 1 := by
        rw [ord, heq, step, if_neg he]
      have hlt' : i + oddCount n i + 1 < t := by
        apply lt_of_le_of_ne (show i + oddCount n i + 1 ≤ t from hlt)
        intro he'
        rw [he', ht] at hspike
        omega
      have heven : (3 * site n i + 1) % 2 = 0 := by omega
      rw [oddCount, ho, show i + 1 + (oddCount n i + 1) = i + oddCount n i + 1 + 1 by omega]
      refine ⟨hlt', ?_⟩
      rw [ord, hspike, show site n (i+1) = shortcut (site n i) by rfl,
        shortcut, if_neg he, step, if_pos heven]

/-- The strict ordinary envelope forces a strict ballot condition
    along every nonempty shortcut prefix up to the binary scale. -/
theorem good_ballot {n k : ℕ} (hg : Good n) (hk : 2 ^ k ≤ n) : Ballot n k := by
  obtain ⟨t, hfirst, hpass⟩ := hg
  intro i hi hik
  have hp : (2 : ℕ) ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hik
  obtain ⟨hle, heq⟩ := ballot_prefix hfirst.1 (hp.trans hk)
  have hclock := hpass (i + oddCount n i) (by omega) hle
  rw [heq] at hclock
  exact ballot_of_clock (ballot_site_size n i) hclock

end CollatzNaturalClock
