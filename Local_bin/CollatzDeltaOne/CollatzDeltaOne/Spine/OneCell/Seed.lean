import CollatzDeltaOne.Spine.Statement

/-! Exact floor-log tests for both cutoffs. The decisions use only the
input, the small bases, and the two precomputed powers of two. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false

def belowStart (x : ℕ) : Bool :=
  decide (Nat.log 3 (Nat.log 2 x / 1099511627776) < 17179869184)

def seedRange (X : ℕ) : Bool := belowStart ((X - 1) / 5)

private theorem log_cut (b x e : ℕ) (hb : 1 < b) (he : 0 < e) :
    Nat.log b x < e ↔ x < b^e := by
  have hp : 0 < b := lt_trans (by decide : 0 < (1:ℕ)) hb
  constructor
  · intro h
    exact (Nat.lt_pow_succ_log_self hb x).trans_le (Nat.pow_le_pow_right hp (Nat.succ_le_of_lt h))
  · intro h
    by_cases hx : x = 0
    · subst x
      simpa using he
    · by_contra! hge
      exact (not_le_of_gt h)
        ((Nat.pow_le_pow_right hp hge).trans (Nat.pow_log_le_self b hx))

private theorem nested_cut (q a x : ℕ) (hq : 0 < q) (ha : 0 < a) :
    Nat.log 3 (Nat.log 2 x / q) < a ↔ x < 2^(q * 3^a) := by
  rw [log_cut 3 _ a (by decide) ha, Nat.div_lt_iff_lt_mul hq, Nat.mul_comm (3^a) q]
  exact log_cut 2 x _ (by decide) (Nat.mul_pos hq (pow_pos (by decide) a))

theorem belowStart_iff (x : ℕ) : belowStart x = true ↔ x < 2^(Q*L) := by
  have hq : (2 : ℕ)^40 = 1099511627776 := by decide
  have ha : (2 : ℕ)^34 = 17179869184 := by decide
  have h := nested_cut (2^40) (2^34) x (by decide) (by decide)
  rw [belowStart, decide_eq_true_eq, ← hq, ← ha]
  exact h

private theorem scaled_cut (X s : ℕ) (hs : 0 < s) :
    (X - 1) / 5 < s ↔ X ≤ 5 * s := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 5)]
  omega

theorem seedRange_iff (X : ℕ) :
    seedRange X = true ↔ X ≤ 5 * 2^(Q*L) := by
  rw [seedRange, belowStart_iff]
  exact scaled_cut X _ (pow_pos (by decide : 0 < (2:ℕ)) (Q*L))

end CollatzDeltaOne.OneCell
