import CollatzNaturalClock.Spine.Defs

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

def window (e N d m : ℕ) : Prop :=
  64 * 2 ^ e * 4 ^ m * 3 ^ d ≤ 3 ^ m * N ∧
  3 * (3 ^ m * N) < 4 * (64 * 2 ^ e * 4 ^ m * 3 ^ d)

def band (N : ℕ) : Finset ℕ :=
  Finset.Icc (Nat.sqrt (L N)) (2 * Nat.sqrt (L N))

theorem band_size (N : ℕ) : L N ≤ (band N).card ^ 2 := by
  rw [band, Nat.card_Icc,
    show 2 * Nat.sqrt (L N) + 1 - Nat.sqrt (L N) = Nat.sqrt (L N) + 1 by omega]
  exact (Nat.lt_succ_sqrt' (L N)).le

private def scheduleFits (e N d m : ℕ) : Prop :=
  64 * 2 ^ e * 4 ^ m * 3 ^ d ≤ 3 ^ m * N

private instance scheduleDecidable (e N d : ℕ) : DecidablePred (scheduleFits e N d) :=
  fun m => by unfold scheduleFits; infer_instance

/-- Two powers of three pay for three powers of two. -/
private theorem schedule_powers {s l : ℕ} (h : 2 * s ≤ l) :
    (2 : ℕ) ^ s * 2 ^ l ≤ 3 ^ l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← pow_add, show s + (2 * s + t) = 3 * s + t by omega,
    pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2 : ℕ) ^ 3 ≤ 3 ^ 2) s)
    (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) t)

private theorem schedule_start {e N d : ℕ} (hN : N ≠ 0)
    (hs : 2 * (6 + e + 2 * d) ≤ L N) : scheduleFits e N d (L N) := by
  have hc : (64 : ℕ) * 2 ^ e * 3 ^ d ≤ 2 ^ (6 + e + 2 * d) := by
    rw [pow_add, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 2 ^ 2) d)
  have he : (4 : ℕ) ^ L N = 2 ^ L N * 2 ^ L N := mul_pow (2 : ℕ) 2 (L N)
  unfold scheduleFits
  calc
    _ = (64 * 2 ^ e * 3 ^ d * 2 ^ L N) * 2 ^ L N := by rw [he]; ring
    _ ≤ 3 ^ L N * N :=
      Nat.mul_le_mul ((Nat.mul_le_mul_right _ hc).trans (schedule_powers hs))
        (Nat.pow_log_le_self 2 hN)

/-- At the far end of the search interval, (4/3)^3 > 2 forces failure. -/
private theorem schedule_stop (e N d : ℕ) :
    ¬ scheduleFits e N d (3 * (L N + 1)) := by
  have hu : N < 2 ^ (L N + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N
  have hc : (3 : ℕ) ^ (3 * (L N + 1)) * N < 4 ^ (3 * (L N + 1)) := by
    calc
      _ < 3 ^ (3 * (L N + 1)) * 2 ^ (L N + 1) :=
        Nat.mul_lt_mul_of_pos_left hu (by positivity)
      _ ≤ _ := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by decide : (3 : ℕ) ^ 3 * 2 ≤ 4 ^ 3) _
  intro h
  unfold scheduleFits at h
  have h₁ : 1 ≤ (64 : ℕ) * 2 ^ e := Nat.succ_le_of_lt (by positivity)
  have h₂ : 1 ≤ (3 : ℕ) ^ d := Nat.succ_le_of_lt (by positivity)
  have hm : (4 : ℕ) ^ (3 * (L N + 1)) ≤ 64 * 2 ^ e * 4 ^ (3 * (L N + 1)) * 3 ^ d := by
    calc
      _ = 1 * 4 ^ (3 * (L N + 1)) * 1 := by rw [one_mul, mul_one]
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
  exact (not_lt_of_ge (hm.trans h)) hc

private theorem schedule_window {e N d m : ℕ}
    (h : scheduleFits e N d m) (hnext : ¬ scheduleFits e N d (m + 1)) :
    window e N d m := by
  refine ⟨h, ?_⟩
  unfold scheduleFits at hnext
  have hlt := lt_of_not_ge hnext
  rw [pow_succ, pow_succ] at hlt
  calc
    _ = 3 ^ m * 3 * N := by ac_rfl
    _ < 64 * 2 ^ e * (4 ^ m * 4) * 3 ^ d := hlt
    _ = _ := by ac_rfl

/-- The selected depth is a bounded search. Increasing the displacement
    d can only decrease the largest admissible depth. -/
theorem schedule (e M : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ f : ℕ → ℕ,
      (∀ d ∈ band N, window e N d (f d) ∧ M ≤ f d ∧ d ≤ f d ∧
        d ^ 2 ≤ 4 * f d ∧ f d ≤ 16 * d ^ 2 ∧ f d ≤ 8 * L N) ∧
      (∀ a ∈ band N, ∀ b ∈ band N, a < b → f b ≤ f a) := by
  refine ⟨2 + 2 ^ ((M + e + 16) ^ 2), Nat.le_add_right _ _, ?_⟩
  intro N hN
  have hN₂ : 2 ≤ N := (Nat.le_add_right 2 (2 ^ ((M + e + 16) ^ 2))).trans hN
  have hp : (2 : ℕ) ^ ((M + e + 16) ^ 2) ≤ N := by omega
  have hr : M + e + 16 ≤ Nat.sqrt (L N) :=
    Nat.le_sqrt'.2 (Nat.le_log_of_pow_le (by decide) hp)
  have h16 : 16 ≤ Nat.sqrt (L N) := by omega
  have hlarge : 16 * Nat.sqrt (L N) ≤ L N :=
    (Nat.mul_le_mul_right _ h16).trans (Nat.sqrt_le _)
  let B := 3 * (L N + 1)
  let f (d : ℕ) := Nat.findGreatest (scheduleFits e N d) B
  refine ⟨f, ?_, ?_⟩
  · intro d hd
    rw [band, Finset.mem_Icc] at hd
    obtain ⟨hd₁, hd₂⟩ := hd
    have hs : 2 * (6 + e + 2 * d) ≤ L N := by omega
    have hstart := schedule_start (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hN₂)) hs
    have hb : L N ≤ B := by unfold B; omega
    have hfit : scheduleFits e N d (f d) := Nat.findGreatest_spec hb hstart
    have hlo : L N ≤ f d := Nat.le_findGreatest hb hstart
    have hhi : f d < B := by
      refine lt_of_le_of_ne (Nat.findGreatest_le (P := scheduleFits e N d) B) ?_
      intro he
      change f d = B at he
      rw [he] at hfit
      exact schedule_stop e N d hfit
    have hnext : ¬ scheduleFits e N d (f d + 1) :=
      Nat.findGreatest_is_greatest (P := scheduleFits e N d) (n := B)
        (k := f d + 1) (Nat.lt_succ_self _) hhi
    have hdlo : d ^ 2 ≤ 4 * L N := by
      calc
        _ ≤ (2 * Nat.sqrt (L N)) ^ 2 := Nat.pow_le_pow_left hd₂ _
        _ = 4 * Nat.sqrt (L N) ^ 2 := mul_pow (2 : ℕ) _ 2
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    have hdhi : L N < 4 * d ^ 2 := by
      calc
        _ < (Nat.sqrt (L N) + 1) ^ 2 := Nat.lt_succ_sqrt' _
        _ ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ = 4 * d ^ 2 := mul_pow (2 : ℕ) d 2
    unfold B at hhi
    refine ⟨schedule_window hfit hnext, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro a _ b _ hab
    refine Nat.findGreatest_mono_left (P := scheduleFits e N b)
      (Q := scheduleFits e N a) ?_ B
    intro m hm
    have hpow : (3 : ℕ) ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hab.le
    unfold scheduleFits at hm ⊢
    exact (Nat.mul_le_mul_left _ hpow).trans hm

end CollatzNaturalClock
