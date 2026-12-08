import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubAxioms_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! AX04.02 independent discharge target. No import of the cubic
summability proof: the termwise comparison is independent of it. -/

noncomputable section
open scoped BigOperators LSeries.notation
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_innerComparison_provided : AX04_InnerComparison := by
  intro i r n
  by_cases hn : n = 0
  · subst n
    simp
  · have hnposNat : 0 < n := Nat.pos_of_ne_zero hn
    have hn1Nat : 1 ≤ n := by omega
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast hnposNat
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn1Nat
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

end NumberTheory.FrontdoorSpecialisation2
