import ModifiedNSE.GalerkinCoefficientLimit
import ModifiedNSE.PhysicalFourierSynthesis

/-! A velocity reconstructed from the limiting Fourier coefficients on the unit torus. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalLimitVelocity
noncomputable section

open scoped ContDiff

variable {d : ℕ}

/-- A single physical velocity for the selected Galerkin tower. -/
def velocity {ν : ℝ} {b : Coeff d} (g : PeriodicGalerkinTower ν b) : Physical.Velocity d :=
  fun t => PhysicalFourierSynthesis.field (GalerkinCoefficientLimit.coeff g t)

/-- The synthesized time-zero slice equals the original torus field pointwise. -/
theorem initial (a : Physical.Field d) (ha : Periodic.Admissible a) {ν : ℝ}
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) : velocity g 0 = a := by
  unfold velocity
  rw [GalerkinCoefficientLimit.physical_coeff_initial a ha g,
    PhysicalFourierSynthesis.field_coeff a ha]

/-- Every forward spatial slice is smooth, including the initial slice. -/
theorem spatial_smooth (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d => velocity g t (Periodic.quotientPoint x)) := by
  unfold velocity
  apply PhysicalFourierSynthesis.field_contDiff
  intro i m
  obtain ⟨B, _, hb⟩ := GalerkinCoefficientLimit.all_orders a ha m
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg
    (LatticeMoments.weight_nonneg m k) (norm_nonneg _)) ?_ (hb g t ht).1
  intro k
  have h : ‖GalerkinCoefficientLimit.coeff g t k i‖ ≤
      Wiener.mass (GalerkinCoefficientLimit.coeff g t) k :=
    Finset.single_le_sum (fun j _ => norm_nonneg (GalerkinCoefficientLimit.coeff g t k j))
      (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left h (LatticeMoments.weight_nonneg m k)

/-- Every admissible datum has a physical Fourier reconstruction at the
explicit viscosity, with its exact initial field and smooth forward slices. -/
theorem exists_velocity (a : Physical.Field d) (ha : Periodic.Admissible a) :
    ∃ g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a),
      velocity g 0 = a ∧ ∀ t : ℝ, 0 ≤ t →
        ContDiff ℝ ∞ (fun x : Periodic.Space d => velocity g t (Periodic.quotientPoint x)) := by
  obtain ⟨g⟩ := periodicGalerkinTower_nonempty (Monster.viscosity_pos a).le
    (Physical.coeff a) (ViscosityUnion.physical_reality a)
    (DimensionInitial.physical_coeff_solenoidal a ha)
  exact ⟨g, initial a ha g, fun _ ht => spatial_smooth a ha g ht⟩

end
end ModifiedNSE.PhysicalLimitVelocity
