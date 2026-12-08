import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled
import Frontdoor.NativeArithmetic

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

open NumberTheory.Frontdoor

/-- Zero-indexed maximal-digit bounds: a first difference at j uses denom b (j+1). -/
structure FullDigitBounds : Prop where
  digit : ∀ b : ℕ, 2 ≤ b → ∀ j : ℕ,
    variableTerm b (alphabet b 1) j ≤
      1 / ((weight b 1 j : ℝ) * (denom b j : ℝ))
  tail : ∀ b : ℕ, 2 ≤ b → ∀ j : ℕ,
    variableTail b (alphabet b 1) (j + 1) ≤
      2 / ((weight b 1 (j + 1) : ℝ) * (denom b (j + 1) : ℝ))
  cutoff : ∀ b : ℕ, 2 ≤ b → ∀ j : ℕ,
    (j + 3)^2 ≤ weight b 1 j

theorem kx01_maximal_admissible (b : ℕ) (hb : 2 ≤ b) :
    Admissible b 1 (alphabet b 1) := by
  intro j
  exact ⟨(by decide : 1 ≤ 2).trans
    ((arithmeticCertificate_of_variable_tail b hb).alphabet_two 1 (by norm_num) le_rfl j),
    le_rfl⟩

theorem kx01_digit_bounds_from_frontdoor : FullDigitBounds := by
  constructor
  · intro b hb j
    exact variableTerm_le_weight_denom b hb 1 (alphabet b 1)
      (kx01_maximal_admissible b hb) j
  · intro b hb j
    have h := (value_sub_finitePrefix_bounds b hb 1 (by norm_num) le_rfl
      (alphabet b 1) (kx01_maximal_admissible b hb) (j + 1)).2
    rw [value_sub_finitePrefix_eq_variableTail b hb 1 (alphabet b 1)
      (kx01_maximal_admissible b hb) (j + 1)] at h
    exact h
  · intro b hb j
    exact cutoff_le_weight b 1 j (cubic_cutoff b hb j)

end NumberTheory.FrontdoorSpecialisation2.Kings
