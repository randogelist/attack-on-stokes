import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.CubicMajorant_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Initial AX04 construction: compare the actual shifted L-series,
including its zero term, with the exact cubic majorant. -/

noncomputable section

open scoped BigOperators LSeries.notation

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_inner_term_le (i : DirichletLIndex) (r n : ℕ) :
    ‖LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ ax04CubicMajorant n := by
  by_cases hn : n = 0
  · subst n
    simp [ax04CubicMajorant]
  · have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have ht : 3 ≤ 2 * i.weight + 1 + 2 * r := by
      have hw := i.weight_pos
      omega
    have hchar : ‖i.primitive.character (n : ZMod i.primitive.modulus)‖ ≤ 1 :=
      i.primitive.character.norm_le_one _
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_natCast,
      norm_div, norm_pow, Complex.norm_natCast]
    change ‖i.primitive.character (n : ZMod i.primitive.modulus)‖ /
      (n : ℝ) ^ (2 * i.weight + 1 + 2 * r) ≤ 1 / (n : ℝ) ^ 3
    calc
      _ ≤ 1 / (n : ℝ) ^ (2 * i.weight + 1 + 2 * r) :=
        div_le_div_of_nonneg_right hchar (pow_pos hnpos _).le
      _ ≤ 1 / (n : ℝ) ^ 3 := by
        apply one_div_le_one_div_of_le (pow_pos hnpos _)
        first
        | exact pow_le_pow_right₀ hn1 ht
        | gcongr

theorem ax04_inner_norm_summable (i : DirichletLIndex) (r : ℕ) :
    Summable (fun n : ℕ => ‖LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖) := by
  refine ax04_cubicMajorant_summable.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ax04_inner_term_le i r n

theorem ax04_inner_summable (i : DirichletLIndex) (r : ℕ) :
    Summable (LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ)) :=
  (ax04_inner_norm_summable i r).of_norm

theorem ax04_uniform_bound (i : DirichletLIndex) (r : ℕ) :
    ‖dirichletLValue i r‖ ≤ dirichletLBound := by
  change ‖∑' n : ℕ, LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ dirichletLBound
  exact tsum_of_norm_bounded ax04_cubicMajorant_hasSum
    (ax04_inner_term_le i r)

end NumberTheory.FrontdoorSpecialisation2
