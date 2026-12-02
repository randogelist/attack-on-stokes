import Spine.Bridges.TensorChart
namespace AttackOnStokes.Bridges.SpatialTensor
open MeasureTheory Set FourierTrace FluxMatrix
open scoped ENNReal InnerProductSpace
noncomputable section

abbrev weight {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α) (e : ℕ) (x : α) := M.m x^(((e:ℝ)/2)/2)

namespace Euclidean
open SpatialFlux.Euclidean
variable (d : ℕ)
abbrev q (a b : FluxChart.H (m d)) := FluxMatrix.integral volume (raw d a) (raw d b)

private def kernel : TensorChart.Kernel volume (weight (m d) d) (FluxChart.H (m d)) (FluxMatrix.Matrix (d+2)) where
  q := q d
  meas := (m d).meas.pow measurable_const
  measQ a b := (FluxMatrix.measurable volume (FluxNorm.raw_measurable _ _ _) (FluxNorm.raw_measurable _ _ _)).aestronglyMeasurable
  C := (SobolevProduct.euclidean d).choose
  finite := (SobolevProduct.euclidean d).choose_spec.1
  bound a b := by
    have hp (z : FourierTrace.Euclidean (d+2)) : 0 < SobolevProduct.bessel z := by unfold SobolevProduct.bessel; positivity
    have hm (z : FourierTrace.Euclidean (d+2)) : (m d).m z = (SobolevProduct.bessel z)^2 := by
      unfold SobolevProduct.bessel; rw [Real.sq_sqrt (by positivity)]; rfl
    apply (FluxNorm.energy_order (m d) _ hp hm d (q d a b)).le.trans
    change SobolevProduct.energy volume SobolevProduct.bessel d (fun x => ‖q d a b x‖ₑ) ≤ _
    have hi := (FluxMatrix.energy_bound volume SobolevProduct.bessel d (raw d a) (raw d b)).trans <|
      (SobolevProduct.euclidean d).choose_spec.2 _ _ (FluxNorm.raw_measurable _ _ _).enorm (FluxNorm.raw_measurable _ _ _).enorm
    have E (u : FluxChart.H (m d)) : SobolevProduct.energy volume SobolevProduct.bessel (d+1) (fun x => ‖raw d u x‖ₑ)=‖u‖ₑ^2 := by
      simpa [raw,SpatialFlux.alpha,m,FourierTrace.euclidean] using FluxNorm.energy_input _ _ hp hm (d+1) u
    exact hi.trans_eq (by rw [E,E])
  addL := FluxMatrix.add_left volume (input d)
  addR := FluxMatrix.add_right volume (input d)
  smulL := FluxMatrix.smul_left volume (input d)
  smulR := FluxMatrix.smul_right volume (input d)

def B := TensorChart.bilinear (kernel d)
theorem coefficients_B (a b : FluxChart.H (m d)) :
    ∀ᵐ z ∂volume, B d a b z=weight (m d) d z • q d a b z := TensorChart.rep _ _ _
theorem norm_B (a b : FluxChart.H (m d)) :
    ‖B d a b‖ ≤ Real.sqrt (SobolevProduct.euclidean d).choose.toReal*‖a‖*‖b‖ := TensorChart.norm_le _ _ _
#print axioms coefficients_B
end Euclidean

namespace Periodic
open SpatialFlux.Periodic
variable (d : ℕ) (hom : Bool)
abbrev q (a b : FluxChart.H (m d hom)) (z : FourierTrace.Lattice (d+2)) :=
  FluxMatrix.integral Measure.count (raw d hom a) (raw d hom b) z.1

private def kernel : TensorChart.Kernel Measure.count (weight (m d hom) d) (FluxChart.H (m d hom)) (FluxMatrix.Matrix (d+2)) where
  q := q d hom
  meas := (m d hom).meas.pow measurable_const
  measQ a b := (measurable_of_countable _).aestronglyMeasurable
  C := (SobolevProduct.periodic d hom).choose
  finite := (SobolevProduct.periodic d hom).choose_spec.1
  bound a b := by
    have hm (z : FourierTrace.Lattice (d+2)) : (m d hom).m z=(rho d hom z.1)^2 := by
      cases hom <;> simp [rho,SobolevProduct.latticeRadius,z.2,m,FourierTrace.periodic,latticeEigen,
        Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi^2*∑ i, (z.1 i : ℝ)^2),Real.sq_sqrt (by positivity : 0 ≤ 1+4*Real.pi^2*∑ i, (z.1 i : ℝ)^2)]
    have hp (z : FourierTrace.Lattice (d+2)) : 0 < rho d hom z.1 := by
      have hh := (m d hom).one_le z
      rw [hm z] at hh
      have hn : 0 ≤ rho d hom z.1 := by unfold rho SobolevProduct.latticeRadius; split <;> positivity
      nlinarith
    apply (FluxNorm.energy_order (m d hom) _ hp hm d (q d hom a b)).le.trans
    have hi := (FluxMatrix.energy_bound Measure.count (rho d hom) d (raw d hom a) (raw d hom b)).trans <|
      (SobolevProduct.periodic d hom).choose_spec.2 _ _ (measurable_of_countable _) (measurable_of_countable _)
    rw [full_input_energy,full_input_energy] at hi
    apply le_trans _ hi
    change (∫⁻ z : FourierTrace.Lattice (d+2), _ ∂Measure.count) ≤ ∫⁻ z : G d, _ ∂Measure.count
    rw [lintegral_count,lintegral_count]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective _
  addL a b c z := FluxMatrix.add_left Measure.count (input d hom) a b c z.1
  addR a b c z := FluxMatrix.add_right Measure.count (input d hom) a b c z.1
  smulL c a b z := FluxMatrix.smul_left Measure.count (input d hom) c a b z.1
  smulR c a b z := FluxMatrix.smul_right Measure.count (input d hom) c a b z.1

def B := TensorChart.bilinear (kernel d hom)
theorem coefficients_B (a b : FluxChart.H (m d hom)) :
    ∀ᵐ z ∂Measure.count, B d hom a b z=weight (m d hom) d z • q d hom a b z := TensorChart.rep _ _ _
theorem norm_B (a b : FluxChart.H (m d hom)) :
    ‖B d hom a b‖ ≤ Real.sqrt (SobolevProduct.periodic d hom).choose.toReal*‖a‖*‖b‖ := TensorChart.norm_le _ _ _
#print axioms coefficients_B
end Periodic
end
end AttackOnStokes.Bridges.SpatialTensor