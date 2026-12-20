import OZDI.Spine.Specialization

namespace OZDI

/-- Only the image of the polynomial evaluation map needs injective transport. -/
theorem restricted_specialization {ι A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (x : ι → A)
    (hx : AlgebraicIndependent ℚ x)
    (hf : ∀ p q : MvPolynomial ι ℚ,
      f (MvPolynomial.aeval x p) = f (MvPolynomial.aeval x q) →
      MvPolynomial.aeval x p = MvPolynomial.aeval x q) :
    AlgebraicIndependent ℚ (fun i => f (x i)) := by
  change Function.Injective (MvPolynomial.aeval (fun i => f (x i)))
  have he : MvPolynomial.aeval (fun i => f (x i)) =
      f.comp (MvPolynomial.aeval x) := by
    ext i
    simp
  rw [he]
  intro p q hpq
  exact hx (hf p q hpq)

end OZDI
