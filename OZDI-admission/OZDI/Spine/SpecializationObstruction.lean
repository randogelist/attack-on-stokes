import Mathlib

namespace OZDI

/-- An independent family cannot contain a zero coordinate. -/
theorem independent_coordinate_ne_zero {ι A : Type*}
    [CommRing A] [Algebra ℚ A] (x : ι → A)
    (hx : AlgebraicIndependent ℚ x) (i : ι) : x i ≠ 0 := by
  intro h
  have hinj : Function.Injective (MvPolynomial.aeval x) := hx
  have he : MvPolynomial.aeval x (MvPolynomial.X i) =
      MvPolynomial.aeval x (0 : MvPolynomial ι ℚ) := by
    simp [h]
  exact MvPolynomial.X_ne_zero (hinj he)

/-- Specializing an independent coordinate to zero destroys independence. -/
theorem zero_specialization_obstruction {ι A B : Type*}
    [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : ι → A) (i : ι)
    (h : f (x i) = 0) :
    ¬ AlgebraicIndependent ℚ (fun j => f (x j)) := by
  intro hi
  exact independent_coordinate_ne_zero _ hi i h

end OZDI
