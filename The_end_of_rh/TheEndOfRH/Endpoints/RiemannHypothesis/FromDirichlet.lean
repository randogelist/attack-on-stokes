import TheEndOfRH.Endpoints.DirichletGRH.FromUniversal
import TheEndOfRH.Endpoints.RiemannHypothesis.Statement
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open Complex
open scoped Real

/-! Left-half-plane zero exclusion is adapted verbatim (private name only)
from the retained CayleyGolPhi/ZeroEquivalence.lean in the historical
AHVR-4330-v6 donor, source baseline 310cd699e9e9f4a9ab641cbbf308b4ae3f2f27c8.
No historical RH or GRH axiom is imported. -/
private theorem nontrivial_zeta_ne_zero_of_re_le_zero {s : ℂ}
    (hs : s.re ≤ 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) :
    riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero]
    norm_num
  · have hw_re : 1 ≤ (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hw_nat : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
      intro n h
      have hreal := congrArg Complex.re h
      rw [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hreal
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hw_ne_one : (1 : ℂ) - s ≠ 1 := fun h => hs0 (by linear_combination -h)
    have hFE := riemannZeta_one_sub hw_nat hw_ne_one
    rw [show (1 : ℂ) - (1 - s) = s by ring] at hFE
    rw [hFE]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
    · exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    · exact Complex.Gamma_ne_zero_of_re_pos (one_pos.trans_le hw_re)
    · intro hcos
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hpi : (π : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : (π : ℂ) * (1 - s) = (2 * (k : ℂ) + 1) * (π : ℂ) := by
        linear_combination 2 * hk
      have h3 : (1 : ℂ) - s = 2 * (k : ℂ) + 1 :=
        mul_left_cancel₀ hpi (by linear_combination h2)
      have hs_eq : s = -2 * (k : ℂ) := by
        linear_combination -h3
      have hk_re : s.re = -2 * (k : ℝ) := by
        rw [hs_eq]
        simp [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
      have hk0 : 0 ≤ k := by
        by_contra hneg
        push_neg at hneg
        have hkR : (k : ℝ) < 0 := by exact_mod_cast hneg
        have hpos : (0 : ℝ) < s.re := by
          rw [hk_re]
          nlinarith
        linarith
      have hkne : k ≠ 0 := by
        rintro rfl
        exact hs0 (by simpa using hs_eq)
      have hk1 : 1 ≤ k := by omega
      refine htriv ⟨(k - 1).toNat, ?_⟩
      rw [hs_eq, show ((((k - 1).toNat : ℕ) : ℂ)) = (k : ℂ) - 1 by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k - 1)]
        push_cast
        ring]
      ring
    · exact riemannZeta_ne_zero_of_one_le_re hw_re

/-- The conductor-one primitive character gives the literal Mathlib RH.
The nontrivial-zero strip reduction is proved, not added as a premise. -/
theorem DIRICHLET_TO_RIEMANN (h : DIRICHLET_GRH) : CLASSICAL_RH := by
  unfold CLASSICAL_RH _root_.RiemannHypothesis
  intro s hz htriv _hs1
  have hlo : 0 < s.re := by
    by_contra hn
    exact nontrivial_zeta_ne_zero_of_re_le_zero (not_lt.mp hn) htriv hz
  have hhi : s.re < 1 := by
    by_contra hn
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hn) hz
  exact h 1 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one s hlo hhi (by simpa using hz)

/-- Literal RH is a direct downward specialization of a fixed Universal
family with a literal primitive Dirichlet cover. This path does not use any
Dedekind/Hecke/Artin factorization or reverse implication. -/
theorem CLASSICAL_RH_OF_UNIVERSAL_DIRICHLET_COVER
    (U : UniversalCompletedLFamily)
    (C : ZeroCover literalDirichletFamily U)
    (h : UNIVERSAL_RH U) : CLASSICAL_RH :=
  DIRICHLET_TO_RIEMANN (DIRICHLET_GRH_OF_UNIVERSAL_COVER U C h)

/-- When the family is extended before Master is assumed, the exact
Dirichlet coverage is constructed, rather than supplied as a new input. -/
theorem CLASSICAL_RH_OF_FIXED_EXTENDED_UNIVERSAL
    (U : UniversalCompletedLFamily)
    (h : UNIVERSAL_RH (withLiteralDirichlet U)) : CLASSICAL_RH :=
  DIRICHLET_TO_RIEMANN (EXTENDED_UNIVERSAL_TO_LITERAL_DIRICHLET U h)

end TheEndOfRH
