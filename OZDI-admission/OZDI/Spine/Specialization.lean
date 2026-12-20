import Mathlib

namespace OZDI

/-- Independence transfers through an injective algebra specialization. -/
theorem specialization {ι A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (hf : Function.Injective f) (x : ι → A)
    (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => f (x i)) := by
  change Function.Injective (MvPolynomial.aeval (fun i => f (x i)))
  have he : MvPolynomial.aeval (fun i => f (x i)) =
      f.comp (MvPolynomial.aeval x) := by
    ext i
    simp
  rw [he]
  exact hf.comp hx

end OZDI
