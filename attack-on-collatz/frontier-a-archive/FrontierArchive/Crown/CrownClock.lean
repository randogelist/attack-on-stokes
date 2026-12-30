import FrontierArchive.Crown.Arithmetic
import FrontierArchive.Imports

/-!
Exact shortcut clocks for CROWN packets.

The positive coefficient c may be lambda * 3^b.  The diagonal identity
requires only positivity of c; coprimality is unnecessary for this statement.
All identities below concern the actual shortcut map from Arithmetic.lean.
-/

namespace CollatzHalfHeight

theorem iter_succ_first (t n : ℕ) :
    iter (t + 1) n = iter t (shortcut n) := by
  calc
    iter (t + 1) n = iter (1 + t) n := by rw [Nat.add_comm t 1]
    _ = iter t (iter 1 n) := iter_add 1 t n
    _ = iter t (shortcut n) := rfl

/-- A dyadic initial segment has exactly its displayed shortcut clock. -/
theorem iter_pow_two (h m : ℕ) : iter h (2 ^ h * m) = m := by
  induction h with
  | zero => simp only [pow_zero, one_mul, iter_zero]
  | succ h ih =>
      have hp : 2 ^ (h + 1) * m = 2 * (2 ^ h * m) := by
        rw [pow_succ]
        ring
      rw [hp, iter_succ_first, shortcut_double]
      exact ih

/-- The a odd shortcut steps in a CROWN diagonal packet, without subtraction. -/
theorem CROWN_DIAGONAL_ADD_ONE (c a x : ℕ) (hc : 0 < c)
    (hx : x + 1 = c * 2 ^ a) :
    iter a x + 1 = c * 3 ^ a := by
  induction a generalizing c x with
  | zero => simpa only [pow_zero, mul_one, iter_zero] using hx
  | succ a ih =>
      have hx2 : x + 1 = 2 * (c * 2 ^ a) := by
        calc
          x + 1 = c * 2 ^ (a + 1) := hx
          _ = 2 * (c * 2 ^ a) := by rw [pow_succ]; ring
      have hodd : x % 2 ≠ 0 := by omega
      have hstep : shortcut x + 1 = (3 * c) * 2 ^ a := by
        rw [shortcut, if_neg hodd]
        have hlinear : (3 * x + 1) / 2 + 1 = 3 * (c * 2 ^ a) := by
          omega
        calc
          (3 * x + 1) / 2 + 1 = 3 * (c * 2 ^ a) := hlinear
          _ = (3 * c) * 2 ^ a := by ring
      rw [iter_succ_first]
      calc
        iter a (shortcut x) + 1 = (3 * c) * 3 ^ a :=
          ih (3 * c) (shortcut x) (by omega) hstep
        _ = c * 3 ^ (a + 1) := by rw [pow_succ]; ring

/-- The usual diagonal identity, with its natural-number subtractions justified. -/
theorem CROWN_DIAGONAL (c a : ℕ) (hc : 0 < c) :
    iter a (c * 2 ^ a - 1) = c * 3 ^ a - 1 := by
  have hp : 0 < c * 2 ^ a := by positivity
  have hx : c * 2 ^ a - 1 + 1 = c * 2 ^ a := by omega
  have hd := CROWN_DIAGONAL_ADD_ONE c a (c * 2 ^ a - 1) hc hx
  omega

/-- Initial halving, the CROWN diagonal, and final halving use h+a+t steps. -/
theorem CROWN_PACKET_CLOCK (c a h t x m : ℕ) (hc : 0 < c)
    (hx : x + 1 = c * 2 ^ a)
    (hBoundary : c * 3 ^ a = 2 ^ t * m + 1) :
    iter (h + a + t) (2 ^ h * x) = m := by
  have hdiag : iter a x = 2 ^ t * m := by
    have hd := CROWN_DIAGONAL_ADD_ONE c a x hc hx
    omega
  calc
    iter (h + a + t) (2 ^ h * x) =
        iter t (iter a (iter h (2 ^ h * x))) := by
          rw [iter_add (h + a) t, iter_add h a]
    _ = iter t (iter a x) := by rw [iter_pow_two]
    _ = iter t (2 ^ t * m) := by rw [hdiag]
    _ = m := iter_pow_two t m

/-- Exact affine packet identity; the additive defect has not been discarded. -/
theorem CROWN_PACKET_AFFINE_ADD (c a h t x m : ℕ)
    (hx : x + 1 = c * 2 ^ a)
    (hBoundary : c * 3 ^ a = 2 ^ t * m + 1) :
    2 ^ (h + a + t) * m + 2 ^ h * 2 ^ a =
      3 ^ a * (2 ^ h * x) + 2 ^ h * 3 ^ a := by
  calc
    2 ^ (h + a + t) * m + 2 ^ h * 2 ^ a =
        (2 ^ h * 2 ^ a) * (2 ^ t * m + 1) := by
          rw [pow_add, pow_add]
          ring
    _ = (2 ^ h * 2 ^ a) * (c * 3 ^ a) := by rw [hBoundary]
    _ = (2 ^ h * 3 ^ a) * (c * 2 ^ a) := by ring
    _ = (2 ^ h * 3 ^ a) * (x + 1) := by rw [hx]
    _ = 3 ^ a * (2 ^ h * x) + 2 ^ h * 3 ^ a := by ring

/-- The exact same affine identity in the real scalars used by the Green bound. -/
theorem CROWN_PACKET_REAL_AFFINE (c a h t x m : ℕ)
    (hx : x + 1 = c * 2 ^ a)
    (hBoundary : c * 3 ^ a = 2 ^ t * m + 1) :
    (2 : ℝ) ^ (h + a + t) * (m : ℝ) =
      (3 : ℝ) ^ a * ((2 : ℝ) ^ h * (x : ℝ)) +
        (2 : ℝ) ^ h * ((3 : ℝ) ^ a - (2 : ℝ) ^ a) := by
  have hn := CROWN_PACKET_AFFINE_ADD c a h t x m hx hBoundary
  have hr : (2 : ℝ) ^ (h + a + t) * (m : ℝ) +
      (2 : ℝ) ^ h * (2 : ℝ) ^ a =
      (3 : ℝ) ^ a * ((2 : ℝ) ^ h * (x : ℝ)) +
        (2 : ℝ) ^ h * (3 : ℝ) ^ a := by
    exact_mod_cast hn
  nlinarith

end CollatzHalfHeight
