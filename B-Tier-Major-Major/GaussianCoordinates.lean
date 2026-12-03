/-! Coordinate elimination for the two polarizations and the three frequency components. -/

namespace StrongMeasureman.GaussianCoordinates

/-- A property of the two polarization indices follows from its two values. -/
theorem polarization_cases {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) (i : Fin 2) : P i :=
  Fin.cases h₀ (Fin.cases h₁ (fun j => j.elim0)) i

/-- Two three-dimensional frequencies agreeing on their coordinates are equal. -/
theorem frequency_ext {α : Type _} {k l : Fin 3 → α}
    (h₀ : k 0 = l 0) (h₁ : k 1 = l 1) (h₂ : k 2 = l 2) : k = l :=
  funext (Fin.cases h₀ (polarization_cases (P := fun i => k i.succ = l i.succ) h₁ h₂))

end StrongMeasureman.GaussianCoordinates
