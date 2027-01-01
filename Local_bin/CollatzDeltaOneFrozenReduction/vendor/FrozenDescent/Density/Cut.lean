/- Adapted from Level.Descent.Density.Cut by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Base.ShiftCentre
public import FrozenDescent.Base.RivalGain

/-! A cut at the last minimum of the excess odd count. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

/-- A running minimum of q times the odd count minus p times the elapsed time. -/
def Low (p q x t : ℕ) : Prop :=
  ∀ i ≤ t, q * oddCount x t + p * i ≤ q * oddCount x i + p * t

theorem low_zero (p q x : ℕ) : Low p q x 0 := by
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]

variable {x p q t i d : ℕ}

theorem Low.left (h : Low p q x t) (hi : i ≤ t) :
    q * oddCount (advance x i) (t - i) ≤ p * (t - i) := by
  have he := h i hi
  have hj := joint x i (t - i)
  rw [Nat.add_sub_of_le hi] at hj
  rw [hj, mul_add] at he
  rw [Nat.mul_sub]
  omega

theorem Low.suffix (h : Low p q x t) (hi : i ≤ t) :
    Low p q (advance x i) (t - i) := by
  intro j hj
  have e := h (i + j) (by omega)
  have eq := joint x i (t - i)
  rw [Nat.add_sub_of_le hi] at eq
  rw [joint, eq, mul_add, mul_add, mul_add] at e
  rw [Nat.mul_sub]
  omega

theorem gain_add (x i d : ℕ) :
    gain x (i + d) = gain x i * gain (advance x i) d := by
  rw [gain, joint, pow_add, pow_add, gain, gain]
  ring

theorem gain_one (x : ℕ) :
    4 * (advance x 1 : ℝ) + 2 = gain x 1 * (4 * x + 2) + 1 := by
  have he : 2 * (2 * (advance x 1 : ℝ) + 1) =
      3 ^ (x % 2) * (2 * (x : ℝ) + 1) + 1 := by
    exact_mod_cast (step x 0)
  simp only [gain, oddCount, Function.iterate_zero_apply, zero_add, pow_one]
  linarith

/-- The offset is the sum of the gains on the proper suffixes, in centred coordinates. -/
theorem centred (x t : ℕ) :
    4 * (advance x t : ℝ) + 2 = gain x t * (4 * x + 2) +
      ∑ j ∈ range t, gain (advance x (t - j)) j := by
  induction t generalizing x with
  | zero => simp [gain, oddCount, advance]
  | succ t ih =>
    have hs : ∑ j ∈ range t, gain (advance x (t + 1 - j)) j =
        ∑ j ∈ range t, gain (advance (advance x 1) (t - j)) j := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show t + 1 - j = 1 + (t - j) by omega, Slide.add]
    rw [sum_range_succ, hs, Nat.add_sub_cancel_left, Nat.add_comm t 1,
      Slide.add, gain_add, ih, gain_one]
    ring

end CollatzLocal.Descent
end
