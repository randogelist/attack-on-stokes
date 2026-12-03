import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! A common unit phase preserves the cross-spectrum of two Fourier coefficients
after any two complex-linear measurements. The measurements can be chosen
independently at each frequency. -/

namespace PriorityBase.PhasePower

open scoped InnerProductSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup F]

theorem projected_power_smul [NormedSpace ℂ F] (P : E →ₗ[ℂ] F)
    {c : ℂ} (hc : ‖c‖ = 1) (v : E) :
    ‖P (c • v)‖ ^ 2 = ‖P v‖ ^ 2 := by
  rw [map_smul, norm_smul, hc, one_mul]

/-- Two different phases leave their relative phase in the measured cross-spectrum. -/
theorem projected_inner_smul_smul [InnerProductSpace ℂ F] (P Q : E →ₗ[ℂ] F)
    (a b : ℂ) (u v : E) :
    ⟪P (a • u), Q (b • v)⟫_ℂ = (star a * b) * ⟪P u, Q v⟫_ℂ := by
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, mul_assoc]
  rfl

theorem projected_inner_smul [InnerProductSpace ℂ F] (P Q : E →ₗ[ℂ] F)
    {c : ℂ} (hc : ‖c‖ = 1) (u v : E) :
    ⟪P (c • u), Q (c • v)⟫_ℂ = ⟪P u, Q v⟫_ℂ := by
  rw [projected_inner_smul_smul]
  change (starRingEnd ℂ c * c) * _ = _
  rw [Complex.conj_mul', hc]
  simp

end PriorityBase.PhasePower
