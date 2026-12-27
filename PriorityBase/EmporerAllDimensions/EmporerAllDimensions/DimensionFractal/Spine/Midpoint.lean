import EmporerAllDimensions.DimensionFractal.Spine.Joint

/-!
# The ternary cuts of the rational step −1/2

At depth r the midpoint is the integer with r ternary ones. The fixed
row has period 3^r. On one full period its even-index samples are the
moving row with alternating signs.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

def mid : ℕ → ℕ
  | 0 => 0
  | r+1 => 3 * mid r + 1

theorem mid_spec (r : ℕ) : 2 * mid r + 1 = 3 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mid, pow_succ, ← ih]
    ring

theorem mid_lt (r : ℕ) : mid r < 3 ^ r := by
  rw [← mid_spec]
  omega

/-- Conditions on the r least significant digits. High digits are unrestricted. -/
def digits02 : ℕ → ℕ → Prop
  | 0, _ => True
  | r+1, b => (b % 3 = 0 ∨ b % 3 = 2) ∧ digits02 r (b/3)

def digits01 : ℕ → ℕ → Prop
  | 0, _ => True
  | r+1, b => (b % 3 = 0 ∨ b % 3 = 1) ∧ digits01 r (b/3)

def twos : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, b => if b % 3 = 2 then twos r (b/3) + 1 else twos r (b/3)

theorem D_mid_step (r b : ℕ) :
    D (mid (r+1)) b = D (mid r) (b/3) * D 1 (b%3) := by
  have h := D_ternary (mid r) (b/3) (1 : Fin 3) (low b)
  rw [joinLow] at h
  exact h

theorem P_mid_step (r b : ℕ) :
    P (mid (r+1)) b = P (mid r) (b/3) * P 1 (b%3) := by
  have h := P_ternary (mid r) (b/3) (1 : Fin 3) (low b)
  rw [joinLow] at h
  exact h

private theorem D_digit_one : D 1 1 = 0 := by decide
private theorem D_digit_two : D 1 2 = -1 := by decide
private theorem P_digit_zero : P 1 0 = 1 := by decide
private theorem P_digit_one : P 1 1 = 1 := by decide
private theorem P_digit_two : P 1 2 = 0 := by decide

/-- The fixed row retains the two outer ternary digits, periodically. -/
theorem D_mid_hit (r b : ℕ) : hit (D (mid r) b) = 1 ↔ digits02 r b := by
  induction r generalizing b with
  | zero => simp [mid, digits02, hit]
  | succ r ih =>
    rw [D_mid_step, hit_mul, digits02]
    have h : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases h with h | h | h <;>
      simp [h, D_digit_one, D_digit_two, show hit 0 = 0 by decide,
        show hit 1 = 1 by decide, show hit (-1) = 1 by decide, ih]

theorem D_mid_signed (r b : ℕ) (h : digits02 r b) :
    D (mid r) b = (-1 : ZMod 3) ^ twos r b := by
  induction r generalizing b with
  | zero => simp [mid, twos]
  | succ r ih =>
    rw [digits02] at h
    rw [D_mid_step, ih (b/3) h.2, twos]
    rcases h.1 with h₀ | h₂
    · simp [h₀]
    · simp [h₂, D_digit_two, pow_succ]

theorem D_mid_period (r a b : ℕ) :
    D (mid r) (3 ^ r * a + b) = D (mid r) b := by
  induction r generalizing b with
  | zero => simp [mid]
  | succ r ih =>
    have he : 3 ^ (r+1) * a + b = 3 * (3 ^ r * a) + b := by
      rw [pow_succ]
      ring
    rw [he, D_mid_step, D_mid_step r b,
      show (3 * (3 ^ r * a) + b) / 3 = 3 ^ r * a + b / 3 by omega,
      show (3 * (3 ^ r * a) + b) % 3 = b % 3 by omega, ih]

/-- On the width-3^r window, the moving row retains digits zero and one. -/
theorem P_mid_hit (r b : ℕ) (hb : b < 3 ^ r) :
    hit (P (mid r) b) = 1 ↔ digits01 r b := by
  induction r generalizing b with
  | zero =>
    rw [pow_zero] at hb
    obtain rfl : b = 0 := by omega
    simp [mid, digits01, hit, P]
  | succ r ih =>
    rw [pow_succ] at hb
    have hq : b / 3 < 3 ^ r := by omega
    rw [P_mid_step, hit_mul, digits01]
    have h : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases h with h | h | h <;>
      simp [h, P_digit_zero, P_digit_one, P_digit_two, show hit 0 = 0 by decide,
        show hit 1 = 1 by decide, ih (b/3) hq]

/-- Only the origin belongs to both midpoint supports, on the whole row. -/
theorem J_mid_one (r b : ℕ) : J (mid r) b = 1 ↔ b = 0 := by
  induction r generalizing b with
  | zero =>
    cases b with
    | zero => simp [J, mid, P]
    | succ b =>
      have hp : P 0 (b+1) = 0 := by
        unfold P
        rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos b), Nat.cast_zero]
      simp [J, mid, hp]
  | succ r ih =>
    rw [J_step, mid, show (3 * mid r + 1) % 3 = 1 by omega,
      show (3 * mid r + 1) / 3 = mid r by omega]
    by_cases h : b % 3 = 0
    · have hq : b / 3 = 0 ↔ b = 0 := by omega
      simp [h, ih, hq]
    · have hb : b ≠ 0 := by omega
      simp [h, hb]

private theorem neg_one_triple (n : ℕ) :
    (-1 : ZMod 3) ^ (3*n) = (-1 : ZMod 3) ^ n := by
  rw [pow_mul, show (-1 : ZMod 3) ^ 3 = -1 by decide]

/-- Alternating decimation identifies the two midpoint rows exactly.
The last digit 2 in b creates a last digit 1 in 2b, killing both sides. -/
theorem D_mid_double (r b : ℕ) (hb : b < 3 ^ r) :
    D (mid r) (2*b) = (-1 : ZMod 3) ^ b * P (mid r) b := by
  induction r generalizing b with
  | zero =>
    rw [pow_zero] at hb
    obtain rfl : b = 0 := by omega
    simp [mid, P]
  | succ r ih =>
    rw [pow_succ] at hb
    have hq : b / 3 < 3 ^ r := by omega
    rw [D_mid_step, P_mid_step]
    have h : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases h with h | h | h
    · have hs : (-1 : ZMod 3) ^ b = (-1 : ZMod 3) ^ (b/3) := by
        exact (congrArg (fun n : ℕ => (-1 : ZMod 3) ^ n)
          (show b = 3*(b/3) by omega)).trans (neg_one_triple (b/3))
      rw [show 2*b/3 = 2*(b/3) by omega, show 2*b%3 = 0 by omega, h,
        ih (b/3) hq, D_zero_right, P_digit_zero, hs, mul_one, mul_one]
    · have hs : (-1 : ZMod 3) ^ b = (-1 : ZMod 3) ^ (b/3) * (-1) := by
        calc
          _ = (-1 : ZMod 3) ^ (3*(b/3) + 1) :=
            congrArg (fun n : ℕ => (-1 : ZMod 3) ^ n) (by omega)
          _ = _ := by rw [pow_succ, neg_one_triple]
      rw [show 2*b/3 = 2*(b/3) by omega, show 2*b%3 = 2 by omega, h,
        ih (b/3) hq, D_digit_two, P_digit_one, hs, mul_one, mul_right_comm]
    · rw [show 2*b%3 = 1 by omega, h, D_digit_one, P_digit_two, mul_zero,
        mul_zero, mul_zero]

end EmporerAllDimensions.DimensionFractal
