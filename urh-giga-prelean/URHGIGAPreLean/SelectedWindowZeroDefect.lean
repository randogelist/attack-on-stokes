import URHGIGAPreLean.GIGAZeroDefect

/-!
# Selected-window zero-defect transfer from the fixed-scalar CX endpoint

This module isolates the direct conditional route: when CX_GIGA_GP is
instantiated at the exact analytic scalar Wstar = A0 * Zplus, its native
certificate supplies GIGA_GP for the reduced norm denominator and exponent
table of that same scalar. The residual denominator is therefore exactly 1.

The selected-window estimate is left as an explicit input; this module only
removes its denominator-defect term. No window existence or zero-exclusion
theorem is asserted here.
-/

set_option autoImplicit false

namespace URHGIGAPreLean

open GPArithmetic

/-- The logarithmic residual defect vanishes for the exact scalar supplied
by the fixed-scalar CX premise. -/
theorem cx_giga_gp_logResidual_eq_zero
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q) :
    ∃ b : ℕ, ∃ κ : ℕ →₀ ℕ,
      b ≠ 0 ∧ Real.log (residual b κ : ℝ) = 0 := by
  obtain ⟨b, κ, hb, hκ, hres⟩ :=
    cx_giga_gp_residual_eq_one hCX Q D
  refine ⟨b, κ, hb, ?_⟩
  rw [hres]
  norm_num

/-- Remove the exact denominator-defect term from a selected-window
remainder estimate. The scalar, denominator and table must be the same
ones supplied by the fixed-scalar CX certificate. -/
theorem selectedRemainder_of_CX_zeroDefect
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q)
    (main error remainder scale : ℝ)
    (hscale : scale ≠ 0)
    (hbound : remainder ≤ main + error +
      (Classical.choose (Classical.choose_spec
        (cx_giga_gp_logResidual_eq_zero hCX Q D))).1 / scale) :
    remainder ≤ main + error := by
  obtain ⟨b, κ, hb, hlog⟩ := cx_giga_gp_logResidual_eq_zero hCX Q D
  have hbound' : remainder ≤ main + error + 0 / scale := by
    simpa [hlog] using hbound
  simpa using hbound'

end URHGIGAPreLean
