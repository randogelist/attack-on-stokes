import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous phase alignment for the radial test

In §102.2 it suffices to retain half the total positive mass. Six equal
sectors per angle suffice for this, uniformly in the initial spacing.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open scoped Real

private def sector (x : ℝ) : Fin 6 :=
  ⟨⌊6 * Int.fract x⌋₊, by
    have hn : 0 ≤ 6 * Int.fract x := mul_nonneg (by norm_num) (Int.fract_nonneg x)
    apply (Nat.floor_lt hn).2
    norm_num <;> linarith only [Int.fract_lt_one x]⟩

private theorem sector_bounds (x : ℝ) :
    ((sector x).val : ℝ) ≤ 6 * Int.fract x ∧
      6 * Int.fract x < ((sector x).val : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Int.fract_nonneg x)),
    Nat.lt_floor_add_one (6 * Int.fract x)⟩

private theorem sector_cos {x y : ℝ} (h : sector x = sector y) :
    (1 : ℝ) / 2 ≤ Real.cos ((x - y) * (2 * π)) := by
  have hx := sector_bounds x
  have hy := sector_bounds y
  rw [h] at hx
  have hd : |Int.fract x - Int.fract y| ≤ (1 : ℝ) / 6 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have ha : |(Int.fract x - Int.fract y) * (2 * π)| ≤ π / 3 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_le_mul_of_nonneg_right hd Real.two_pi_pos.le).trans (le_of_eq (by ring))
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [Real.pi_pos] : π / 3 ≤ π) ha
  have he : (Int.fract x - Int.fract y) * (2 * π) =
      (x - y) * (2 * π) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) * (2 * π) := by
    rw [Int.cast_sub]
    unfold Int.fract
    ring
  rw [Real.cos_pi_div_three, Real.cos_abs, he, Real.cos_sub_int_mul_two_pi] at hc
  exact hc

/-- In every block starting with spacing `N`, a single multiplier makes all
the real parts at least one half. No arithmetic condition on the phases is needed. -/
theorem align_six (b : ℕ) (θ : Fin b → ℝ) (N : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ^ b ∧ ∀ i, (1 : ℝ) / 2 ≤ Real.cos (((k * N : ℕ) : ℝ) * θ i) := by
  let box : Fin (6 ^ b + 1) → Fin b → Fin 6 :=
    fun q i => sector ((((q.val * N : ℕ) : ℝ) * θ i) / (2 * π))
  have hcard : Fintype.card (Fin b → Fin 6) < Fintype.card (Fin (6 ^ b + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨p, q, hpq, heq⟩ :
      ∃ p q : Fin (6 ^ b + 1), p.val < q.val ∧ box p = box q := by
    obtain ⟨a, c, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    rcases lt_or_gt_of_ne hne with hac | hca
    · exact ⟨a, c, hac, h⟩
    · exact ⟨c, a, hca, h.symm⟩
  refine ⟨q.val - p.val, Nat.sub_pos_of_lt hpq,
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ q.isLt), ?_⟩
  intro i
  have hs : sector ((((q.val * N : ℕ) : ℝ) * θ i) / (2 * π)) =
      sector ((((p.val * N : ℕ) : ℝ) * θ i) / (2 * π)) := congrFun heq.symm i
  have hc := sector_cos hs
  rw [← sub_div, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hc
  rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N hpq.le), sub_mul]
  exact hc

/-- The bound used in §102.2. -/
theorem align (b : ℕ) (θ : Fin b → ℝ) (N : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ^ b ∧ ∀ i, (1 : ℝ) / 2 ≤ Real.cos (((k * N : ℕ) : ℝ) * θ i) := by
  obtain ⟨k, hk, hkb, hcos⟩ := align_six b θ N
  exact ⟨k, hk, hkb.trans (Nat.pow_le_pow_left (by decide : 6 ≤ 8) b), hcos⟩

end Secondgen.Admission.OddURH.RadialHeat

end
