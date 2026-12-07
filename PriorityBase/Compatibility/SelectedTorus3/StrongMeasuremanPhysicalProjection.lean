import Spine.Bridges.FluxEnergy
import SingularClosure.Galerkin

/-! # The Leray projection on physical lattice coefficients

Identify the periodic graph's orthogonal projection and its ordered tensor
flux with their component formulas in the unit-period Fourier convention.
-/

open AttackOnStokes.Bridges FourierTrace
open scoped BigOperators InnerProductSpace

namespace StrongMeasureman.PhysicalProjection
noncomputable section

/-- Contraction with the physical wave vector includes the unit-period factor. -/
theorem wave_inner (k : SingularClosure.Frequency) (v : Velocity 3) :
    ⟪FluxEnergy.wave (fun j => (k j : ℝ)), v⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ j, (k j : ℂ) * v j := by
  simp [PiLp.inner_apply, RCLike.inner_apply, FluxEnergy.wave, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc, map_ofNat]

private theorem cancel_wave_scale (c x s d : ℂ) (hc : c ≠ 0) :
    (c * s) / (c ^ 2 * d) * (c * x) = x * s / d := by
  calc
    _ = (c ^ 2 * (x * s)) / (c ^ 2 * d) := by ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Includes the zero frequency, where both projections act by the identity. -/
theorem project_apply (k : SingularClosure.Frequency) (v : Velocity 3) (i : Fin 3) :
    ProjectedTensor.project (FluxEnergy.wave (fun j => (k j : ℝ))) v i =
      SingularClosure.coefficientLeray k (fun j => v j) i := by
  by_cases hk : k = 0
  · subst k
    have zero_wave : FluxEnergy.wave (fun j : Fin 3 => ((0 : SingularClosure.Frequency) j : ℝ)) = 0 := by
      ext j
      simp [FluxEnergy.wave]
    rw [zero_wave, ProjectedTensor.project_formula]
    simp [SingularClosure.coefficientLeray]
  · let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
    have scale : ((‖FluxEnergy.wave (fun j => (k j : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        c ^ 2 * ∑ j, (k j : ℂ) ^ 2 := by
      rw [FluxEnergy.square_wave]
      dsimp [c]
      push_cast
      ring
    have coord : FluxEnergy.wave (fun j => (k j : ℝ)) i = c * (k i : ℂ) := by
      simp [FluxEnergy.wave, c]
    rw [ProjectedTensor.project_formula, SingularClosure.coefficientLeray, if_neg hk]
    change v i - (_ / _ * FluxEnergy.wave (fun j => (k j : ℝ)) i) = _
    rw [wave_inner, scale, coord]
    exact congrArg (v i - ·) (cancel_wave_scale c (k i) _ _ hc)

/-- The positive ordered tensor divergence has multiplier +2πi. -/
theorem flux_apply (k : SingularClosure.Frequency) (a b : Velocity 3) (i : Fin 3) :
    ProjectedTensor.flux (FluxEnergy.wave (fun j => (k j : ℝ))) a b i =
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (∑ j, (k j : ℂ) * a j)) *
        SingularClosure.coefficientLeray k (fun j => b j) i := by
  rw [ProjectedTensor.flux, map_smul, PiLp.smul_apply, smul_eq_mul, wave_inner, project_apply]
  ring

#print axioms project_apply
#print axioms flux_apply

end
end StrongMeasureman.PhysicalProjection
