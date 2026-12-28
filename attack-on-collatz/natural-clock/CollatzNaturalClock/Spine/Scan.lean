import CollatzNaturalClock.Spine.Defs

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- All tests run on finite ranges of ordinary times. The rise at an odd
input is tested before its following halving. -/
def scanPass (n t : ℕ) : Prop :=
  (ord n t = 1 ∧ ∀ j ∈ Finset.range t, ord n j ≠ 1) ∧
  ∀ j ∈ Finset.range (t + 1), 0 < j → 4 ^ j * ord n j ^ 3 < 3 ^ j * n ^ 3

instance scanPassDecidable (n t : ℕ) : Decidable (scanPass n t) := by
  unfold scanPass
  infer_instance

def scanGood (N n : ℕ) : Prop :=
  ∃ t ∈ Finset.range (8 * (L N + 1) + 1), scanPass n t

instance scanGoodDecidable (N n : ℕ) : Decidable (scanGood N n) := by
  unfold scanGood
  infer_instance

/-- Executable integer count on [N/2,N), including a possible hit at t=0. -/
def scanCount (N : ℕ) : ℕ := ((shell N).filter (scanGood N)).card

theorem scan_pass_iff (n t : ℕ) : scanPass n t ↔ Pass n t := by
  simp only [scanPass, Pass, First, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · exact fun h => ⟨h.1, fun j hj hjt => h.2 j hjt hj⟩
  · exact fun h => ⟨h.1, fun j hjt hj => h.2 j hj hjt⟩

private theorem scan_block (q : ℕ) :
    (3 : ℕ) ^ (8 * q) * (2 ^ q) ^ 3 ≤ 4 ^ (8 * q) := by
  have h : ((3 : ℕ) ^ 8 * 2 ^ 3) ^ q ≤ (4 ^ 8) ^ q :=
    Nat.pow_le_pow_left (by decide) q
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
  rw [← pow_mul, Nat.mul_comm q 3]
  exact h

/-- Once n < N, the strict comparison at the hit alone bounds its time.
No assumption on the fate of starts outside the predicate is needed. -/
theorem scan_cutoff {N n t : ℕ} (hn : n < N) (hp : Pass n t) :
    t ≤ 8 * (L N + 1) := by
  have hn₂ : n ≤ 2 ^ (L N + 1) := by
    unfold L
    exact (hn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)).le
  let a := 8 * (L N + 1)
  have hbase : 3 ^ a * n ^ 3 ≤ 4 ^ a :=
    (Nat.mul_le_mul_left (3 ^ a) (Nat.pow_le_pow_left hn₂ 3)).trans
      (scan_block (L N + 1))
  by_contra ht
  have ht' : a < t := Nat.lt_of_not_ge ht
  have hfinal := hp.2 t (by omega) le_rfl
  rw [hp.1.1, one_pow, mul_one] at hfinal
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ht'.le
  rw [hb, pow_add, pow_add] at hfinal
  have hle : 3 ^ a * 3 ^ b * n ^ 3 ≤ 4 ^ a * 4 ^ b := by
    calc
      3 ^ a * 3 ^ b * n ^ 3 = 3 ^ a * n ^ 3 * 3 ^ b := by ring
      _ ≤ 4 ^ a * 4 ^ b :=
        Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by decide : 3 ≤ 4) b)
  exact (not_lt_of_ge hle) hfinal

theorem scan_good_iff {N n : ℕ} (hn : n < N) : scanGood N n ↔ Good n := by
  constructor
  · rintro ⟨t, _, hp⟩
    exact ⟨t, (scan_pass_iff n t).mp hp⟩
  · rintro ⟨t, hp⟩
    exact ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le (scan_cutoff hn hp)),
      (scan_pass_iff n t).mpr hp⟩

theorem scanCount_eq (N : ℕ) : scanCount N = count N := by
  classical
  unfold scanCount count selected
  apply congrArg Finset.card
  apply Finset.ext
  intro n
  simp only [shell, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨h.1, (scan_good_iff h.1.1).mp h.2⟩
  · intro h
    exact ⟨h.1, (scan_good_iff h.1.1).mpr h.2⟩

end CollatzNaturalClock
