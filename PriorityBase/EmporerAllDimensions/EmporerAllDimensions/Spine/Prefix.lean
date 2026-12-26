import EmporerAllDimensions.Spine.PeriodicRange
import EmporerAllDimensions.Spine.BX04
import EmporerAllDimensions.Spine.BX05
import EmporerAllDimensions.Spine.BX06
import EmporerAllDimensions.Spine.BX07

/-!
PreLean prefix for BX01–BX07. PeriodicRange imports BX01, BX02 and BX03.
This entry point stops before the mixed range and topology statements in main.
The checks below reference the individual results used by the assembly.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.Prefix

open AttackOnStokes.Bridges.D2_TORUS

#check BX01.address_add
#check BX01.packet_sample
#check BX02.infinite_weighted_bound
#check BX02.lattice_loss
#check BX03.periodic_identity
#check PeriodicRange.levels_iff_moments
#check PeriodicRange.admissible_iff
#check BX04.periodic_physical_product
#check BX05.periodic_evolution
#check BX06.euclidean
#check BX06.project_pad
#check BX07.finite_euclidean_zero
#check BX07.potential_recovery

/-- Raw periodic arrays have a unique torus field with the prescribed cube
coefficients and an unordered reconstruction over the original pair index. -/
theorem periodic_range {d : ℕ} (P : Primes d) (A : Coeff d 0) :
    Admissible A ↔ ∃! u : physicalSpace d,
      (∀ g i, BX03.cubeCoefficient P u.val g i = A i (P.valuation g) 0) ∧
      ∀ (x : Residual d) (i : Fin d),
        HasSum (fun p : PairIndex d 0 =>
          A i p.1 p.2 * BX01.wave (a := d) (b := 0) p.1 p.2 x)
          ((u.val (BX03.torusPoint x) i : ℝ) : ℂ) := by
  constructor
  · intro h
    obtain ⟨u, hu, huniq⟩ := (PeriodicRange.raw_range P A).mp h
    exact ⟨u, ⟨hu, PeriodicRange.synthesis P A u hu⟩, fun v hv => huniq v hv.1⟩
  · rintro ⟨u, ⟨hu, _⟩, huniq⟩
    exact (PeriodicRange.raw_range P A).mpr
      ⟨u, hu, fun v hv => huniq v ⟨hv, PeriodicRange.synthesis P A v hv⟩⟩

end EmporerAllDimensions.Prefix
end
