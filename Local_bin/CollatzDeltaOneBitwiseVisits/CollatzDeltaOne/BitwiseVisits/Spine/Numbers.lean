import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.NormNum

/-! Exact rational comparisons. Integer subgoals use kernel reduction. -/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

structure Ratio where
  num : ℕ
  den : ℕ

namespace Ratio
def val (a : Ratio) : ℝ := (a.num : ℝ) / a.den
def times (a b : Ratio) : Ratio := ⟨a.num * b.num, a.den * b.den⟩

theorem times_val (a b : Ratio) : (a.times b).val = a.val * b.val := by
  simp only [times, val, Nat.cast_mul, div_mul_div_comm]

theorem smaller (a b : Ratio) (ha : 0 < a.den) (hb : 0 < b.den)
    (h : a.num * b.den < b.num * a.den) : a.val < b.val := by
  unfold val
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr ha : (0 : ℝ) < a.den)
      (Nat.cast_pos.mpr hb : (0 : ℝ) < b.den)).mpr
  exact_mod_cast h

theorem pos (a : Ratio) (ha : 0 < a.num) (hb : 0 < a.den) : 0 < a.val :=
  div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
end Ratio

def centerQuote : Ratio := ⟨2097144939978432975608869, 10^14244⟩
def ordinaryQuote : Ratio := ⟨1048572469989216487804434, 10^14244⟩
def fastQuote : Ratio := ⟨7268150511858032750856533, 10^14245⟩
def intervalQuote : Ratio := ⟨3, 2^38053⟩

theorem intervalQuote_eq : intervalQuote.val = (3 : ℝ) / 2^38053 := by
  simp only [intervalQuote, Ratio.val, Nat.cast_pow, Nat.cast_ofNat]

-- Share the denominator proof across both decimal quotes. With the
-- same denominator only the numerators need to be compared.
private theorem decimal_pos : 0 < (10 : ℕ)^14244 := Nat.pow_pos (by decide)

theorem center_binary : (1 : ℝ) / 2^47237 < centerQuote.val := by
  have hh := Ratio.smaller ⟨1,2^47237⟩ centerQuote
    (by decide +kernel) decimal_pos (by decide +kernel)
  simpa only [Ratio.val, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh

theorem ordinary_binary : (1 : ℝ) / 2^47238 < ordinaryQuote.val := by
  have hh := Ratio.smaller ⟨1,2^47238⟩ ordinaryQuote
    (by decide +kernel) decimal_pos (by decide +kernel)
  simpa only [Ratio.val, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh

theorem fast_binary : (1 : ℝ) / 2^47239 < fastQuote.val := by
  have hh := Ratio.smaller ⟨1,2^47239⟩ fastQuote
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Ratio.val, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh

theorem center_lt_interval : centerQuote.val < intervalQuote.val :=
  Ratio.smaller centerQuote intervalQuote decimal_pos
    (by decide +kernel) (by decide +kernel)

theorem ordinary_lt_center : ordinaryQuote.val < centerQuote.val :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (by decide : ordinaryQuote.num < centerQuote.num))
    (Nat.cast_pos.mpr decimal_pos)

theorem fast_lt_half : fastQuote.val < intervalQuote.val / 2 := by
  have h := Ratio.smaller fastQuote (intervalQuote.times ⟨1,2⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Ratio.times_val] at h
  have he : (Ratio.mk 1 2).val = (1:ℝ)/2 := by simp only [Ratio.val, Nat.cast_one, Nat.cast_ofNat]
  rw [he, mul_one_div] at h
  exact h

theorem floor_comparison {δ : ℝ} (hd : (3 : ℝ) / 2^38053 ≤ δ) :
    (2097144939978432975608869 : ℝ) / 10^14244 < δ ∧
    (1 : ℝ) / 2^47237 < δ ∧
    (1048572469989216487804434 : ℝ) / 10^14244 < δ ∧
    (1 : ℝ) / 2^47238 < δ := by
  have hc := center_lt_interval.trans_le (intervalQuote_eq.trans_le hd)
  have ho := ordinary_lt_center.trans hc
  refine ⟨?_, center_binary.trans hc, ?_, ordinary_binary.trans ho⟩
  · simpa only [centerQuote, Ratio.val, Nat.cast_pow, Nat.cast_ofNat] using hc
  · simpa only [ordinaryQuote, Ratio.val, Nat.cast_pow, Nat.cast_ofNat] using ho

/-- Inverse square of the lower density guarantee. -/
def factor : ℝ := 2^76106 / 9

theorem factor_sq : factor = ((2:ℝ)^38053 / 3)^2 := by
  rw [div_pow, ← pow_mul]
  have he : (3:ℝ)^2 = 9 := by norm_num
  rw [he] <;> rfl

theorem factor_lt : factor < (2:ℝ)^94474 := by
  have h := Ratio.smaller ⟨2^76106,9⟩ ⟨2^94474,1⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [factor, Ratio.val, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    div_one] using h

end
end CollatzDeltaOne.BitwiseVisits
