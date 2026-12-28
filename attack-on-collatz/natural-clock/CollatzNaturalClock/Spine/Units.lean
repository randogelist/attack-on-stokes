import CollatzNaturalClock.Spine.Imports

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem unit_block (j : ℕ) :
    ∃ w : ℕ, (2 : ℕ) ^ (2 * 3^j) = 1 + 3^(j+1) * (1 + 3*w) := by
  induction j with
  | zero => exact ⟨0, by decide⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 3^j * (1 + 3*w)^2 + (3^j)^2 * (1 + 3*w)^3, ?_⟩
    rw [pow_succ (3 : ℕ) j, ← mul_assoc (2 : ℕ) (3^j) 3,
      pow_mul (2 : ℕ) (2 * 3^j) 3, hw, pow_succ (3 : ℕ) (j+1), pow_succ (3 : ℕ) j]
    ring

private theorem unit_blocks (j k : ℕ) :
    ∃ w : ℕ, (2 : ℕ)^((2 * 3^j)*k) = 1 + 3^(j+1) * (k + 3*w) := by
  obtain ⟨a, ha⟩ := unit_block j
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + a + 3^j * (k + 3*w) * (1 + 3*a), ?_⟩
    rw [Nat.mul_succ (2 * 3^j) k, pow_add, hw, ha, pow_succ (3 : ℕ) j]
    ring

private theorem unit_digit (e q t : ℕ) :
    ∃ k : ℕ, (q + 2^e * k) % 3 = t % 3 := by
  have hx : (2 : ℕ)^e % 3 ≠ 0 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases (show (2 : ℕ)^e % 3 = 1 ∨ (2 : ℕ)^e % 3 = 2 by omega) with h | h <;>
        rw [h] <;> decide
  have hsq : ((2 : ℕ)^e * 2^e) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show (2 : ℕ)^e % 3 = 1 ∨ (2 : ℕ)^e % 3 = 2 by omega) with h | h <;>
      rw [h] <;> decide
  refine ⟨2^e * (t + 2*q), ?_⟩
  rw [← mul_assoc, Nat.add_mod, Nat.mul_mod (2^e * 2^e), hsq, one_mul]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show q + (t + 2*q) = t + 3*q by ring, Nat.add_mul_mod_self_left]

private theorem unit_reduce (x p a : ℕ) :
    (x + p*a) % (p*3) = (x + p*(a%3)) % (p*3) := by
  have he : x + p*a = x + p*(a%3) + p*3*(a/3) := by
    calc
      _ = x + p*(a%3 + 3*(a/3)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, Nat.add_mul_mod_self_left]

private theorem unit_lift {x v p a : ℕ} (h : x%p = v%p)
    (hd : (x/p + a)%3 = (v/p)%3) :
    (x + p*a) % (p*3) = v % (p*3) := by
  calc
    _ = (x%p + p*(x/p + a)) % (p*3) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
    _ = (v%p + p*(v/p)) % (p*3) := by
      rw [h, unit_reduce (v%p) p (x/p + a), hd, ← unit_reduce]
    _ = _ := by rw [Nat.mod_add_div]

private theorem anchor_size (b : ℕ) : b < (2 : ℕ)^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ (2 : ℕ) b]
    omega

private theorem anchor_succ (v j b : ℕ) (hv : v % 3 ≠ 0) :
    ∃ e : ℕ, b ≤ 2^e ∧ 2^e % 3^(j+1) = v % 3^(j+1) := by
  induction j with
  | zero =>
    have hb : b ≤ (2 : ℕ)^(2*b) := by
      calc
        _ ≤ 2^b := (anchor_size b).le
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have he : (2 : ℕ)^(2*b) % 3 = 1 := by
      obtain ⟨w, hw⟩ := unit_blocks 0 b
      rw [pow_zero, mul_one, pow_one] at hw
      rw [hw, Nat.add_mul_mod_self_left]
    change ∃ e : ℕ, b ≤ 2^e ∧ 2^e % 3 = v % 3
    by_cases h : v%3 = 1
    · exact ⟨2*b, hb, he.trans h.symm⟩
    · refine ⟨2*b+1, hb.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
      rw [pow_succ, Nat.mul_mod, he]
      omega
  | succ j ih =>
    obtain ⟨e, hb, he⟩ := ih
    obtain ⟨k, hk⟩ := unit_digit e (2^e / 3^(j+1)) (v / 3^(j+1))
    obtain ⟨w, hw⟩ := unit_blocks j k
    refine ⟨e + (2 * 3^j)*k, hb.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
    have hex : (2 : ℕ)^(e + (2 * 3^j)*k) =
        2^e + 3^(j+1) * (2^e * (k + 3*w)) := by
      rw [pow_add, hw]
      ring
    rw [hex, pow_succ (3 : ℕ) (j+1)]
    apply unit_lift he
    rw [show 2^e / 3^(j+1) + 2^e * (k + 3*w) =
      2^e / 3^(j+1) + 2^e*k + 3*(2^e*w) by ring, Nat.add_mul_mod_self_left]
    exact hk

/-- An arbitrarily large power of two lies in every ternary unit ball. -/
theorem anchor_power (v r b : ℕ) (hv : v % 3 ≠ 0) :
    ∃ e : ℕ, b ≤ 2^e ∧ 2^e % 3^r = v % 3^r := by
  cases r with
  | zero => exact ⟨b, (anchor_size b).le, by simp only [pow_zero, Nat.mod_one]⟩
  | succ j => exact anchor_succ v j b hv

end CollatzNaturalClock.BX106
