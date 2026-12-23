import URHGIGAPreLean.GIGAZeroDefect

/-!
# Selected-window zero-defect transfer from the fixed-scalar CX endpoint

When CX_GIGA_GP is instantiated at the exact analytic scalar Wstar = A0*Zplus,
its native certificate supplies GIGA_GP for the reduced norm denominator and
exponent table of that same scalar. The residual denominator is therefore
exactly one.

The selected-window estimate remains an explicit input. This module only
removes its denominator-defect term; it does not assert window existence or
zero exclusion.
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

/-- Remove the denominator-defect term from any selected-window remainder
estimate that uses the same denominator/table supplied by CX_GIGA_GP. -/
theorem selectedRemainder_of_CX_zeroDefect
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : CX_GIGA_GP Wstar)
    (Q : Parameters) (D : Data Q)
    (main error remainder scale : ℝ)
    (hbound : ∀ b : ℕ, ∀ κ : ℕ →₀ ℕ,
      b ≠ 0 →
      Real.log (residual b κ : ℝ) = 0 →
      remainder ≤ main + error + Real.log (residual b κ : ℝ) / scale) :
    remainder ≤ main + error := by
  obtain ⟨b, κ, hb, hlog⟩ := cx_giga_gp_logResidual_eq_zero hCX Q D
  have h := hbound b κ hb hlog
  simpa [hlog] using h

end URHGIGAPreLean
