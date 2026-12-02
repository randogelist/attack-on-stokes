import ModifiedNSE.PhysicalClassicalLimit
import ModifiedNSE.JointFourierSynthesis
import ModifiedNSE.PhysicalThresholdRay

/-! Global periodic classical solvability at a datum-dependent viscosity in any finite dimension. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section

open scoped ContDiff

/-- The concrete Fourier-synthesized velocity and normalized pressure solve the physical
equation on every finite forward interval, at the same explicit viscosity. -/
theorem classical_at_witness {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) (T : ℝ) :
    Periodic.ClassicalOn (Monster.viscosity a) a (PhysicalLimitVelocity.velocity g)
      (PhysicalPressure.pressure g) T := by
  apply PhysicalClassicalLimit.classicalOn_of_spacetime a ha g T
  · exact (JointFourierSynthesis.velocity_smooth a ha g).mono
      (fun _ hz => ⟨hz, Set.mem_univ _⟩)
  · exact (JointFourierSynthesis.pressure_smooth a ha g).mono
      (fun _ hz => ⟨hz, Set.mem_univ _⟩)

/-- Every smooth solenoidal zero-mean periodic datum in dimension d admits a global
classical solution at ν = 1 + the datum's viscosity threshold. -/
theorem regular_at_witness {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a) :
    Periodic.Regular (Monster.viscosity a) a := by
  obtain ⟨g⟩ := periodicGalerkinTower_nonempty (Monster.viscosity_pos a).le
    (Physical.coeff a) (ViscosityUnion.physical_reality a)
    (DimensionInitial.physical_coeff_solenoidal a ha)
  exact ⟨PhysicalLimitVelocity.velocity g, PhysicalPressure.pressure g,
    fun T _ => classical_at_witness a ha g T⟩

/-- Every positive viscosity strictly above the explicit Fourier threshold yields
a global classical solution for the original datum. -/
theorem regular_above_fourier_threshold {d : ℕ} (a : Physical.Field d)
    (ha : Periodic.Admissible a) (ν : ℝ) (hν : ViscosityUnion.viscosityThreshold a < ν) :
    Periodic.Regular ν a :=
  regularAboveThreshold_of_explicit (fun b hb => regular_at_witness b hb) a ha ν hν

/-- The union of physical regularity sets over positive viscosities is all of the
smooth solenoidal mean-zero space on the d-dimensional unit torus. -/
theorem monster_theorem_regular_all_dimensions (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    exact Monster.admissible_of_regular ha
  · intro a ha
    apply Set.mem_iUnion.mpr
    exact ⟨⟨Monster.viscosity a, Monster.viscosity_pos a⟩, regular_at_witness a ha⟩

end
end ModifiedNSE
