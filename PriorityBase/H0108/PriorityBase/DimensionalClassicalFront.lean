import MeasuremanPeriodicRegularity
import MeasuremanEuclideanEvolution

/-! Maximal classical fronts on the unit torus and on Euclidean space.
The viscosity is fixed throughout. The front has infinite lifetime for the
inverse-Fourier-mass classes in which a global native solution is available.
-/

namespace PriorityBase.ClassicalFront
open ModifiedNSE Measureman Filter FourierTransform MeasureTheory
open scoped ENNReal

theorem periodic_of_regular {d : ℕ} {ν : ℝ} {a : Physical.Field d}
    (h : Periodic.Regular ν a) :
    ∃ u p, Periodic.MaximalFront ν a u p ⊤ := by
  obtain ⟨u, p, h⟩ := h
  exact ⟨u, p, ENNReal.zero_lt_top, fun T hT _ => h T hT, fun _ _ _ _ _ => le_top⟩

theorem euclidean_of_regular {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    (h : Euclidean.Regular ν a) :
    ∃ u p, Euclidean.MaximalFront ν a u p ⊤ := by
  obtain ⟨u, p, h⟩ := h
  exact ⟨u, p, h, fun _ _ _ _ => le_top⟩

/-- All smooth, solenoidal, mean-zero periodic data satisfying the native
inverse-mass bound admit a maximal classical front, in every dimension. -/
theorem periodic_of_small_inverse_mass {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (a : Physical.Field d) (ha : Periodic.Admissible a)
    (hs : Wiener.C d * periodicDatumInverseMass a < ν) :
    ∃ u p, Periodic.MaximalFront ν a u p ⊤ :=
  periodic_of_regular (periodic_regular_of_small_inverse_mass ha hν hs)

/-- On ℝᵈ the datum is solenoidal Schwartz and the inverse mass is a
Lebesgue Fourier integral. The native small-data theorem requires d > 1. -/
theorem euclidean_of_small_inverse_mass {d : ℕ} (hd : 1 < d) {ν : ℝ}
    (hν : 0 < ν) (a : Euclidean.Datum d)
    (hs : ‖2 * (Real.pi : ℂ) * Complex.I‖ *
      (∫⁻ x, ‖(𝓕 (SchwartzMap.postcompCLM (complexifyVelocity d) a.value)) x‖ₑ / ‖x‖ₑ).toReal
        < ν * (2 * Real.pi)^2) :
    ∃ u p, Euclidean.MaximalFront ν a u p ⊤ :=
  euclidean_of_regular (native_regular_of_small_inverse_mass hd hν a hs)

#print axioms periodic_of_small_inverse_mass
#print axioms euclidean_of_small_inverse_mass

end PriorityBase.ClassicalFront
