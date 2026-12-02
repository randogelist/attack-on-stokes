import ModifiedNSE.Boxes

/-! The degree minus one multiplier for a rescaled periodic box. -/

set_option autoImplicit false

namespace ModifiedNSE.Boxes
noncomputable section
open scoped BigOperators

variable {d : ℕ}

/-- Angular frequency length on the unit torus. On a box of side L its length is divided by L. -/
def unitAngularRadius (k : Mode d) : ℝ := 2 * Real.pi * Real.sqrt (latticeSq k : ℝ)

def boxFrequency (L : ℝ) (k : Mode d) : Fin d → ℝ :=
  fun j => 2 * Real.pi * (k j : ℝ) / L

/-- For each retained coefficient, the inverse frequency multiplier cancels
the extra L in the velocity rescaling, leaving the reciprocal box volume. -/
theorem sampled_inverse_radius (L : ℝ) (hL : 0 < L)
    (aHat : (Fin d → ℝ) → Fin d → ℂ) (k : Mode d) (i : Fin d) :
    (unitAngularRadius k)⁻¹ * ‖sampledPeriodicCoeff L aHat k i‖ =
      (L ^ d)⁻¹ * (unitAngularRadius k / L)⁻¹ * ‖aHat (boxFrequency L k) i‖ := by
  have hnorm : ‖((L / L ^ d : ℝ) : ℂ)‖ = L / L ^ d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hL.le (pow_nonneg hL.le d))]
  unfold sampledPeriodicCoeff boxFrequency
  rw [norm_mul, hnorm]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Finite partial moments of the actual periodic samples have exactly the
Riemann-sum normalization for the whole-space Fourier moment. -/
theorem sampled_inverse_radius_sum (L : ℝ) (hL : 0 < L)
    (aHat : (Fin d → ℝ) → Fin d → ℂ) (S : Finset (Mode d)) :
    (∑ k ∈ S, ∑ i : Fin d, (unitAngularRadius k)⁻¹ * ‖sampledPeriodicCoeff L aHat k i‖) =
      (L ^ d)⁻¹ * ∑ k ∈ S, ∑ i : Fin d,
        (unitAngularRadius k / L)⁻¹ * ‖aHat (boxFrequency L k) i‖ := by
  simp_rw [sampled_inverse_radius L hL aHat]
  simp only [Finset.mul_sum, mul_assoc]

end
end ModifiedNSE.Boxes
