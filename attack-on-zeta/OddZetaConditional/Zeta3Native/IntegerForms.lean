import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer discreteness receiver for the native zeta-three assembly

Adapted from the saved Lean 4.33 `Zeta3Anchor/ArithmeticCriterion.lean`.
Only the elementary irrationality receiver is retained. The final theorem
accepts an eventual geometric bound, so no finite prefix needs repair.
This module has no project axioms or zeta-specific analytic assumptions.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace Zeta3Native

/-- Positive integer linear forms cannot be arbitrarily small at a rational value. -/
theorem irrational_of_positive_small_integer_forms
    (x : ℝ) (L : ℕ → ℝ)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, L n < ε) :
    Irrational x := by
  intro hx
  obtain ⟨q, hq⟩ := hx
  have hd : 0 < q.den := Nat.pos_of_ne_zero (Rat.den_nz q)
  have hdreal : 0 < (q.den : ℝ) := by exact_mod_cast hd
  obtain ⟨n, hn⟩ := hsmall (1 / (q.den : ℝ)) (by positivity)
  obtain ⟨A, B, hAB⟩ := hinteger n
  let m : ℤ := A * q.num + B * (q.den : ℤ)
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num q)
  have hm : (q.den : ℝ) * L n = (m : ℝ) := by
    rw [hAB, ← hq]
    dsimp [m]
    push_cast
    calc
      (q.den : ℝ) * ((A : ℝ) * (q : ℝ) + (B : ℝ)) =
          (A : ℝ) * ((q.den : ℝ) * (q : ℝ)) +
            (B : ℝ) * (q.den : ℝ) := by ring
      _ = (A : ℝ) * (q.num : ℝ) + (B : ℝ) * (q.den : ℝ) := by rw [hmul]
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    rw [← hm]
    exact mul_pos hdreal (hpositive n)
  have hm1 : (m : ℝ) < 1 := by
    rw [← hm]
    calc
      (q.den : ℝ) * L n < (q.den : ℝ) * (1 / (q.den : ℝ)) :=
        mul_lt_mul_of_pos_left hn hdreal
      _ = 1 := by field_simp [ne_of_gt hdreal]
  have hmpos : (0 : ℤ) < m := by exact_mod_cast hm0
  have hmlt : m < (1 : ℤ) := by exact_mod_cast hm1
  omega

/-- An eventual geometric estimate is enough; finitely many early indices
do not enter the irrationality contradiction. -/
theorem irrational_of_eventually_geometric_integer_forms
    (x : ℝ) (L : ℕ → ℝ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hupper : ∀ᶠ n : ℕ in atTop, L n ≤ C * q ^ n) :
    Irrational x := by
  apply irrational_of_positive_small_integer_forms x L hpositive hinteger
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  have hsmall : ∀ᶠ n : ℕ in atTop, C * q ^ n < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn, hnsmall⟩ := (hupper.and hsmall).exists
  exact ⟨n, lt_of_le_of_lt hn hnsmall⟩

end Zeta3Native
