import Spine.Bridges.PeriodicFlux
import Spine.Bridges.SpectralInterpolation
namespace AttackOnStokes.Bridges.CriticalAbsorption
open MeasureTheory Set FourierTrace StokesSpectrum SpectralInterpolation
open scoped ENNReal InnerProductSpace Interval
noncomputable section

/-- Homogeneous unit-torus chart, with physical multiplier 4π²|k|² and no zero mode.
The dimension is d+2, and the dissipation coordinate is at s+1. -/
abbrev M (d : ℕ) := FourierTrace.periodic (d+2) true

def D (d : ℕ) := Real.sqrt (FluxEnergy.periodic d true).choose.toReal
def pairing (d : ℕ) (u : H (M d)) :=
  ⟪SpatialFlux.Periodic.B d true (middle (M d) u) (middle (M d) u),u⟫_ℝ

/-- The order s−1,s+1 duality pairing of the actual signed homogeneous
convection is bounded by the critical size times squared dissipation. -/
theorem periodic_diagonal (d : ℕ) (u : H (M d)) :
    |pairing d u| ≤ D d * ‖J (M d) u‖ * ‖u‖^2 := by
  let m := M d
  let v := middle m u
  let b := SpatialFlux.Periodic.B d true v v
  have E : ‖b‖ ≤ D d * ‖v‖ * ‖v‖ := SpatialFlux.Periodic.norm_B d true v v
  have hl := square_middle m u
  have hD : 0 ≤ D d := Real.sqrt_nonneg _
  calc
    |pairing d u| ≤ ‖b‖*‖u‖ := abs_real_inner_le_norm b u
    _ ≤ (D d*‖v‖*‖v‖)*‖u‖ := mul_le_mul_of_nonneg_right E (norm_nonneg _)
    _ = D d * ‖v‖^2 * ‖u‖ := by ring
    _ ≤ D d * (‖J m u‖*‖u‖) * ‖u‖ := by gcongr
    _ = _ := by dsimp only [m]; ring

/-- The critical quartic action on a finite lifetime prefix has the stated
constant when the native critical budget and supremum estimate hold there. -/
theorem prefix_action (d : ℕ) {T ν μ : ℝ} (hδ : D d*μ < ν) (u : StokesGraph.TimeField (H (M d)) T)
    (trace : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖J (M d) (u t)‖^2 ≤ μ^2)
    (diss : 2*(ν-D d*μ)*‖u‖^2 ≤ μ^2) :
    IntegrableOn (fun t => ‖middle (M d) (u t)‖^4) (Icc 0 T) ∧
    (∫ t in Icc 0 T, ‖middle (M d) (u t)‖^4) ≤ μ^4/(2*(ν-D d*μ)) := by
  obtain ⟨int,h⟩ := fourth_bound (M d) u (sq_nonneg μ) trace
  refine ⟨int,h.trans ?_⟩
  apply (le_div_iff₀ (by linarith : 0 < 2*(ν-D d*μ))).mpr
  calc μ^2*‖u‖^2*(2*(ν-D d*μ)) = μ^2*(2*(ν-D d*μ)*‖u‖^2) := by ring
       _ ≤ μ^2*μ^2 := mul_le_mul_of_nonneg_left diss (sq_nonneg _)
       _ = _ := by ring

#print axioms periodic_diagonal
#print axioms prefix_action
end
end AttackOnStokes.Bridges.CriticalAbsorption