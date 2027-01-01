-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.HeightReserve

/-!
# A smaller entrance height for the same clock and reset mass

The reserved growth and the loss in the trace contribute opposite
powers of three. Their cancellation leaves at most five extra bits
above the net number of halvings.
-/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzLocal.Five FourRoute

private theorem lower_log {b t m : ℕ} (hb : 0 < b) (h : 2 ^ m * b ≤ t) :
    (m : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) := by
  have h' : (2 : ℝ) ^ m ≤ (t : ℝ) / b := by
    rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
    exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl

/-- Given the height of the starting unit, the lower height and both
clocks follow independently of the choice of a path above the threshold. -/
theorem clocks_of_trace {b B u t e r E : ℕ} (hb : Odd b) (hbB : b ≤ B)
    (ht : Odd t) (hBu : B ≤ u) (he : 2 * r + 10 ≤ E)
    (hu : Trace b u 1 e) (h : Trace u t r E) :
    1024 ≤ t ∧ 4 * B ≤ t ∧ ((E - 2 * r : ℕ) : ℝ) ≤ Real.logb 2 ((t : ℝ) / B) ∧
    collatzAccel^[r + 1] t = b ∧ ∃ k : ℕ, collatz^[k] t = b ∧
      (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * ((r + 1 : ℕ) : ℝ) := by
  have hB := hb.pos.trans_le hbB
  have hf : Trace b t (r + 1) (e + E) := by
    rw [Nat.add_comm r 1]
    exact hu.trans h
  have hlo : 2 ^ (E - 2 * r) * B ≤ t :=
    (Nat.mul_le_mul_left _ hBu).trans (h.lower (by omega))
  have h₁ : 2 ^ 10 * B ≤ t :=
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) (by omega))).trans hlo
  refine ⟨(Nat.le_mul_of_pos_right _ hB).trans h₁,
    (Nat.mul_le_mul_right B (by decide : 4 ≤ 2 ^ 10)).trans h₁,
    lower_log hB hlo, hf.accel hb ht, (r + 1) + (e + E), hf.ordinary, ?_⟩
  have he' : 2 * (r + 1) ≤ e + E := by omega
  have hl := lower_log hb.pos (hf.lower he')
  rw [Nat.cast_sub he'] at hl
  push_cast at hl ⊢
  linarith only [hl]

/-- For a route with its own lower bound on intermediate heights,
the final letter need only exceed that prescribed threshold. -/
theorem lift_above {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) :
    ∃ u e : ℕ, Odd u ∧ ¬ 3 ∣ u ∧ B < u ∧ u ≤ 32 * B ∧ Trace b u 1 e := by
  simpa only [pow_zero, one_mul, Nat.succ_lt_succ_iff] using lift_shift hb hu hbB 0

theorem tight_seed {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) :
    ∃ t k : ℕ, Odd t ∧ 1024 ≤ t ∧ 4 * B ≤ t ∧ t ≤ 2 ^ (3746232301 : ℕ) * B ∧
      3740000000 ≤ Real.logb 2 ((t : ℝ) / B) ∧
      0.14 ≤ massAt t 96 ∧ massAt t 95 ≤ 2 * massAt t 96 ∧
      collatzAccel^[5791674] t = b ∧ (∀ i < 5791674, B < collatzAccel^[i] t) ∧
      collatz^[k] t = b ∧ (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (5791674 : ℝ) := by
  obtain ⟨u, e, ho, hz, hl, hh, hbu⟩ := lift_shift hb hu hbB 5791673
  obtain ⟨t, h, ht, hm, _⟩ := chosen_start (q := 99652) rfl ho.pos hz
  obtain ⟨hmass, hratio⟩ := entry_handoff (massAt_nonneg t 0) hm (early_comparison ht.pos)
  have hg : ∀ i ≤ 5791673, B < collatzAccel^[i] t :=
    fun _ hi => guard_shift ht (h.accel ho ht) hl hi
  have hBu : B ≤ u := (hg _ le_rfl).le.trans_eq (h.accel ho ht)
  obtain ⟨hmin, hfour, htall, hacc, k, hord, hcost⟩ :=
    clocks_of_trace hb hbB ht hBu (by decide) hbu h
  have hmax := price_shift h hh (by decide)
  rw [show (3752023969 - 5791673 + 5 : ℕ) = 3746232301 by decide] at hmax
  refine ⟨t, k, ht, hmin, hfour, hmax, le_trans ?_ htall, hmass, hratio,
    hacc, fun i hi => hg i (Nat.le_of_lt_succ hi), hord, ?_⟩
  · norm_num
  · simpa only [show (5791673 + 1 : ℕ) = 5791674 by decide, Nat.cast_ofNat] using hcost

end CollatzLocal.Gate
end
