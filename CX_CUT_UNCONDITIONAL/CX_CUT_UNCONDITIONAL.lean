import UniversalRows

set_option autoImplicit false

noncomputable section

namespace CutConstruction

open CubicMoment CubicDivisor

def CX_CUT_UNCONDITIONAL : Prop :=

  -- E01: Absolute arithmetic core
  (∀ m : ℕ, 1 ≤ m → m ≤ 115 →
    |total (cut coreRows) m| <
      320 * (m : ℝ)^3) ∧

  -- E02: Absolute universal registry
  (∀ S : Registry,
    ∀ m : ℕ, 1 ≤ m → m ≤ 115 →
      |total (cut (UniversalRows S)) m| <
        320 * (m : ℝ)^3) ∧

  -- E03: Every nonconstant monic polynomial
  (∀ xs : List ℤ, xs ≠ [] →
    ∀ k : ℕ, 1 ≤ k → k ≤ 130 →
      |moment (oneCut (filtered xs)) k| <
        256 * (polyCost xs : ℝ) * (k : ℝ)^3) ∧

  -- E04: Cubic specialization X³ - 2
  (∀ k : ℕ, 1 ≤ k → k ≤ 144 →
    |moment (oneCut (filtered [-2, 0, 0])) k| <
      256 * 252 * (k : ℝ)^3) ∧

  -- E05: Exact registry independence
  (∀ S T : Registry,
    ∀ m : ℕ, m < 290 ∨ m % 2 = 1 →
      total (cut (UniversalRows S)) m =
      total (cut (UniversalRows T)) m) ∧

  -- E06: Uniform registry difference
  (∀ S T : Registry,
    ∀ m : ℕ, 1 ≤ m → m ≤ 29869 →
      |total (cut (UniversalRows S)) m -
       total (cut (UniversalRows T)) m| <
        (if m ≤ 28129 then (64 : ℝ) else 320) *
          (m : ℝ)^3) ∧

  -- E07: Unrestricted polynomial moment estimate
  (∀ xs : List ℤ, xs ≠ [] →
    ∀ k : ℕ, 100 ≤ k →
      |moment (oneCut (filtered xs)) k| ≤
        (xs.length : ℝ) *
        (7 / 6 : ℝ)^k *
        (22 / 5 : ℝ) *
        (Real.log
          ((k : ℝ) / (2 * Real.log (k : ℝ))) +
          (3 / 2 : ℝ) / Real.log (k : ℝ)))

-- Final theorem to establish:
-- theorem CX_CUT_UNCONDITIONAL_FINAL :
--     CX_CUT_UNCONDITIONAL

end CutConstruction

end
