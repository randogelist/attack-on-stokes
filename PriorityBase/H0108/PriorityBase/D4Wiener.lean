import Spine.Bridges.D4_WIENER
import ModifiedNSE.PhysicalViscosityMonster

namespace AttackOnStokes.Bridges.D4_WIENER

open ModifiedNSE

noncomputable section

/-- The moment uses the native torus Fourier coefficients and Haar normalization. -/
def nativeContext (d : ℕ) : Context (Physical.Field d) where
  dim := d
  weightedSum := ViscosityUnion.initialMoment
  admissible := ViscosityUnion.smoothData d
  regular := Periodic.Regular

theorem native_witness (d : ℕ) : step1 (nativeContext d) := by
  intro a ha
  exact ⟨Monster.viscosity a, Monster.viscosity_pos a,
    lt_add_of_pos_right _ (show (0:ℝ) < 1 by norm_num)⟩

theorem native_conclusion (d : ℕ) : conclusion (nativeContext d) := by
  constructor
  · intro a ha ν _ habove
    exact regular_above_fourier_threshold a ha ν habove
  · ext a
    constructor
    · rintro ⟨ν, _, hreg⟩
      exact Monster.admissible_of_regular hreg
    · intro ha
      exact ⟨Monster.viscosity a, Monster.viscosity_pos a, regular_at_witness a ha⟩

/-- Every amplitude on the strict sufficient ray has its own global physical
pair at the prescribed viscosity, including the zero-threshold case. -/
theorem native_sufficient_ray {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (s ν : ℝ) (hs : |s| * ViscosityUnion.viscosityThreshold a < ν) :
    Periodic.Regular ν (Periodic.scaleField s a) := by
  apply regular_above_fourier_threshold
  · exact Periodic.admissible_scale s ha
  · simpa only [viscosityThreshold_scale] using hs

#print axioms native_witness
#print axioms native_conclusion
#print axioms native_sufficient_ray

end
end AttackOnStokes.Bridges.D4_WIENER
