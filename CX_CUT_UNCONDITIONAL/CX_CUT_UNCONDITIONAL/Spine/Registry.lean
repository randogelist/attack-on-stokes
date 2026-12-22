import CX_CUT_UNCONDITIONAL.E05
import CX_CUT_Targets

/-! E05 and equivalence with the previous arithmetic statement. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

theorem cubic_cost_real : (polyCost [-2, 0, 0] : ℝ) = 252 := by
  have hc : polyCost [-2, 0, 0] = 252 := by decide
  exact_mod_cast hc

/-- E05 is supplied directly. The cubic normalization and multiplication
order are the only arithmetic formatting changes in the other clauses. -/
theorem frozen_iff_arithmetic : CX_CUT_UNCONDITIONAL ↔ ArithmeticTarget := by
  constructor
  · rintro ⟨core, full, monic, cubic, _, diff, allK⟩
    refine ⟨⟨core, full⟩, monic, ?_, diff, ?_⟩
    · intro k lo hi
      change _ < 256 * (polyCost [-2, 0, 0] : ℝ) * (k : ℝ)^3
      rw [cubic_cost_real]
      exact cubic k lo hi
    · intro xs hx k hk
      simpa only [mul_assoc] using allK xs hx k hk
  · rintro ⟨⟨core, full⟩, monic, cubic, diff, allK⟩
    refine ⟨core, full, monic, ?_, CX_CUT_E05, diff, ?_⟩
    · intro k lo hi
      have step := cubic k lo hi
      change _ < 256 * (polyCost [-2, 0, 0] : ℝ) * (k : ℝ)^3 at step
      rw [cubic_cost_real] at step
      exact step
    · intro xs hx k hk
      simpa only [mul_assoc] using allK xs hx k hk

end CutConstruction
end
