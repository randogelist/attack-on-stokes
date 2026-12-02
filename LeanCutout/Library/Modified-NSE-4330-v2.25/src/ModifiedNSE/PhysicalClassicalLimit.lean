import ModifiedNSE.PhysicalPressure
import ModifiedNSE.PhysicalTimeDerivative
import ModifiedNSE.PhysicalLimitTransport

/-! Assembly of the concrete physical velocity, pressure and torus momentum equation. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalClassicalLimit
noncomputable section

open Set MeasureTheory
open scoped ContDiff
open GalerkinCoefficientLimit (coeff)
open PhysicalFourierSynthesis (scalar derivativeSymbol)
open FourierEvolutionLimit (rhs transport)
open PhysicalLimitVelocity (velocity)
open PhysicalPressure (pressure pressureCoeff)

variable {d : ℕ}

theorem solenoidal (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) (x : Periodic.Torus d) : Periodic.divergence (velocity g t) x = 0 := by
  have hc := (GalerkinCoefficientLimit.physical_limit_of_large a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g ht).1
  have hsol := (GalerkinCoefficientLimit.coeff_constraints g ht hc).2
  exact PhysicalFourierSynthesis.divergence_field (coeff g t)
    (fun i m => FourierRapid.rapid_summable (FourierRapid.rapid_limit a ha g) m ht i) hsol x

/-- The limit satisfies the pointwise unforced NSE, including the right derivative at zero. -/
theorem equation (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    (t : ℝ) (ht : 0 ≤ t) :
    Periodic.EquationAt (Monster.viscosity a) (velocity g) (pressure g) t := by
  intro x i
  have hc := (GalerkinCoefficientLimit.physical_limit_of_large a ha (Monster.viscosity_pos a).le
    (Monster.threshold_le_viscosity a) g ht).1
  have hr := (GalerkinCoefficientLimit.coeff_constraints g ht hc).1
  have hcon :
      (∑ j : Fin d, velocity g t x j *
        Periodic.coordinateDerivative (fun y => velocity g t y i) j x) =
        (scalar (fun k => transport (coeff g t) k i) x).re :=
    PhysicalLimitTransport.convection_eq_transport (coeff g t)
      (fun j m => FourierRapid.rapid_summable (FourierRapid.rapid_limit a ha g) m ht j) hr i x
  rw [PhysicalLimitVelocity.derivative a ha g x i t ht, hcon]
  exact PhysicalPressure.synthesized_momentum a ha g ht i x

/-- Spacetime smoothness of the two synthesized fields suffices for the literal
periodic classical contract; the equation, trace, divergence and both means are proved here. -/
theorem classicalOn_of_spacetime (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) (T : ℝ)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
        velocity g z.1 (Periodic.quotientPoint z.2)) {z | 0 ≤ z.1})
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d =>
        pressure g z.1 (Periodic.quotientPoint z.2)) {z | 0 ≤ z.1}) :
    Periodic.ClassicalOn (Monster.viscosity a) a (velocity g) (pressure g) T := by
  have hsubset : Ico (0 : ℝ) T ×ˢ (univ : Set (Periodic.Space d)) ⊆
      {z : ℝ × Periodic.Space d | 0 ≤ z.1} := fun _ hz => hz.1.1
  exact ⟨PhysicalLimitVelocity.initial a ha g, hu.mono hsubset, hp.mono hsubset,
    fun t ht => equation a ha g t ht.1, fun t ht => solenoidal a ha g ht.1,
    fun t ht => PhysicalLimitVelocity.mean_zero a ha g ht.1,
    fun t ht => PhysicalPressure.mean_zero a ha g ht.1⟩

end
end ModifiedNSE.PhysicalClassicalLimit
