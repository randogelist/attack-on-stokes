import Spine.Bridges.PeriodicFlux
import SingularClosure.FourierProduct
import StrongMeasuremanPhysicalProjection

/-! The counting-measure flux at an integer mode equals the Leray projection of the
full divergence-form transport. The fixed-mode sum already converges absolutely
for square-summable coefficients on the three-torus. -/

namespace StrongMeasureman.PhysicalConvolution

open AttackOnStokes.Bridges SingularClosure MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- View the three physical Fourier components as one velocity vector. -/
abbrev velocity (c : FourierCoeff) (p : Frequency) : FourierTrace.Velocity 3 :=
  WithLp.toLp 2 (c p)

/-- The unprojected tensor divergence summed over every input mode. -/
theorem hasSum_transport (c d : TorusSobolev 0) (k : Frequency) :
    HasSum (fun p : Frequency =>
      (Complex.I * ⟪SpatialFlux.Periodic.k 1 k, velocity c.val p⟫_ℂ) •
        velocity d.val (k - p))
      (WithLp.toLp 2 (fun i => divergenceTransportCoefficient k i c d) :
        FourierTrace.Velocity 3) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).hasSum.mp
  apply Pi.hasSum.mpr
  intro i
  change HasSum (fun p : Frequency =>
    Complex.I * ⟪SpatialFlux.Periodic.k 1 k, velocity c.val p⟫_ℂ * d.val (k - p) i)
      (divergenceTransportCoefficient k i c d)
  rw [divergenceTransportCoefficient_apply]
  refine (hasSum_sum (s := Finset.univ) (fun j _ =>
    ((fourierTensorCoefficient_summable k j i c d).hasSum.mul_left
      (derivativeSymbol j k)))).congr_fun ?_
  intro p
  rw [PhysicalProjection.wave_inner]
  simp only [derivativeSymbol, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- ProjectedTensor's counting-measure integral is exactly the projected
untruncated bilinear Fourier transport, including the zero output mode. -/
theorem projected_integral (c d : TorusSobolev 0) (k : Frequency) :
    ProjectedTensor.integral Measure.count (SpatialFlux.Periodic.k 1)
      (velocity c.val) (velocity d.val) k =
      ProjectedTensor.project (SpatialFlux.Periodic.k 1 k)
        (WithLp.toLp 2 (fun i => divergenceTransportCoefficient k i c d)) := by
  have hs := (ProjectedTensor.project (SpatialFlux.Periodic.k 1 k)).hasSum
    (hasSum_transport c d k)
  change (∫ p : Frequency, ProjectedTensor.flux (SpatialFlux.Periodic.k 1 k)
    (velocity c.val p) (velocity d.val (k - p)) ∂Measure.count) = _
  unfold ProjectedTensor.flux
  calc
    _ = _ := integral_countable (integrable_count_iff.mpr hs.summable.norm)
    _ = _ := by
      simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
        using hs.tsum_eq

/-- Coefficients of the actual periodic chart quadratic map for a represented
array, expressed in the physical owner's full transport normalization. -/
theorem periodic_B_apply (hom : Bool) (a : FluxChart.H (SpatialFlux.Periodic.m 1 hom))
    (c : TorusSobolev 0)
    (hraw : ∀ p : Frequency, SpatialFlux.Periodic.raw 1 hom a p = velocity c.val p)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    FourierTrace.coefficients (SpatialFlux.Periodic.m 1 hom) (SpatialFlux.target 1)
      (SpatialFlux.Periodic.B 1 hom a a) k i =
      coefficientLeray k.val (fullTransportCoefficients c k.val) i := by
  have h := Measure.ae_count_iff.mp (SpatialFlux.Periodic.coefficients_B 1 hom a a) k
  rw [h]
  change ProjectedTensor.integral Measure.count (SpatialFlux.Periodic.k 1)
    (SpatialFlux.Periodic.raw 1 hom a) (SpatialFlux.Periodic.raw 1 hom a) k.val i = _
  rw [funext hraw, projected_integral]
  exact PhysicalProjection.project_apply k.val _ i

/-- For a smooth synthesized real, solenoidal field, the chart nonlinearity is
the Leray projection of the Fourier coefficient of its actual physical convection. -/
theorem periodic_B_convection (hom : Bool) (a : FluxChart.H (SpatialFlux.Periodic.m 1 hom))
    (c : TorusSobolev 0)
    (hraw : ∀ p : Frequency, SpatialFlux.Periodic.raw 1 hom a p = velocity c.val p)
    (hc : ∀ s : ℕ, Memℓp (sobolevWeightedCoeff s c.val) 2)
    (hreal : SpectralReality c.val) (hsol : SpectralSolenoidal c.val)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    FourierTrace.coefficients (SpatialFlux.Periodic.m 1 hom) (SpatialFlux.target 1)
      (SpatialFlux.Periodic.B 1 hom a a) k i =
      coefficientLeray k.val
        (datumFourierCoeff (convection (smoothFourierSynthesis c.val)) k.val) i := by
  rw [smoothFourierSynthesis_convection_coeff c hc hreal hsol]
  exact periodic_B_apply hom a c hraw k i

#print axioms periodic_B_convection
#print axioms hasSum_transport
#print axioms projected_integral
#print axioms periodic_B_apply

end
end StrongMeasureman.PhysicalConvolution
