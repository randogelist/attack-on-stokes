import URHConditional.Spine.Grid
import Mathlib

/-! E01. The rational reconstruction uses the original signed Euclidean division. -/
set_option autoImplicit false
namespace URHFive
open URHConditional

def biasPart (c : Code) (m i : ℕ) : ℚ :=
  (m : ℚ)^4 * c.bias * URHConditional.harmonic (6+i)

def polePart (c : Code) (m i : ℕ) : ℚ :=
  (m : ℚ)^4 * c.pole / (5+(i : ℚ))

def digitPart (c : Code) (m i n : ℕ) : ℚ :=
  (c.digit m n : ℚ) / (n : ℚ)^(6+i)

theorem signed_digit (c : Code) (m i n : ℕ) :
    ⌊digitPart c m i n⌋ = c.digit m n / (n : ℤ)^(6+i) := by
  unfold digitPart
  simpa only [Nat.cast_pow] using
    Rat.floor_intCast_div_natCast (c.digit m n) (n^(6+i))

theorem sample_remainder (c : Code) (m i : ℕ) (hm : 0 < m) :
    (m : ℚ)^4 * sample c m i =
      biasPart c m i + polePart c m i -
        (∑ n ∈ Finset.Icc 2 m, digitPart c m i n) +
        (∑ n ∈ Finset.Icc 2 m, Int.fract (digitPart c m i n)) -
        Int.fract (biasPart c m i) - Int.fract (polePart c m i) := by
  have hw : word c m i = ⌊biasPart c m i⌋ + ⌊polePart c m i⌋ -
      ∑ n ∈ Finset.Icc 2 m, ⌊digitPart c m i n⌋ := by
    simp only [word, biasPart, polePart, signed_digit]
  have hn : (m : ℚ)^4 ≠ 0 := by positivity
  unfold sample
  rw [mul_comm, div_mul_cancel₀ _ hn, hw, Int.cast_sub, Int.cast_add, Int.cast_sum]
  simp only [Int.fract, Finset.sum_sub_distrib]
  ring

end URHFive

#print axioms URHFive.sample_remainder
