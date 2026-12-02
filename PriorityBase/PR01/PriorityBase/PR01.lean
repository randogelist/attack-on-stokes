import AnalyticalEmporerIdentity

/-! The representation component of Priority-Base on the unit three-torus. -/

open Emperor MeasureTheory SingularClosure
open scoped BigOperators Topology

namespace PriorityBase

/-- Arithmetic Fourier coordinates and reconstruction for smooth solenoidal,
mean-zero data. The four coefficient conditions describe the range. -/
theorem PR01 :
    (∃ T : smoothFieldSubmodule ≃L[ℝ] arithmeticSubmodule,
      (∀ (a : smoothFieldSubmodule) (g : PrimeIndex) (i : Fin 3),
        (T a).val g i = ∫ x in unitCube,
          star (fourierCharacter (valuation g) x) * (a.val x i : ℂ)) ∧
      (∀ (b : arithmeticSubmodule) (x : Vec) (i : Fin 3),
        HasSum (fun g : PrimeIndex => b.val g i * fourierCharacter (valuation g) x)
          (((T.symm b).val x i : ℝ) : ℂ))) ∧
    (∀ b : ArithmeticCoeff,
      (EuclideanRapid b ∧ ArithmeticReality b ∧ ArithmeticMeanZero b ∧ ArithmeticSolenoidal b) ↔
        ∃! a : Emperor.SmoothField, ∀ g : PrimeIndex, ∀ i : Fin 3,
          datumFourierCoeff a.val (valuation g) i = b g i) := by
  obtain ⟨coordinates, reconstruct, _⟩ := Emperor.ANALYTICAL_EMPORER_IDENTITY.{0}
  exact ⟨coordinates, reconstruct⟩

end PriorityBase
