import OZDI_asym.FixedOrderZero.Leading
import OZDI_asym.FixedOrderZero.Transport

/-!
# Difference transcendence of the un-differentiated odd-zeta sequence

A polynomial relation with coefficients in ℂ(T) can be multiplied by a
common nonzero denominator in ℂ[T]. We prove the resulting polynomial
test nonzero at all sufficiently large shifts. The threshold may depend
on the polynomial, and the theorem makes no claim of independence of
the numerical constants at a single shift.
-/

noncomputable section

namespace Secondgen.Admission

open Filter OZDIAsym.FixedOrderZero

/-- A fixed nonzero polynomial in a finite window of the odd-zeta sequence
and its index can vanish at only finitely many natural indices. -/
theorem OZDI_FIXED_ORDER_ZERO (d : ℕ)
    (P : MvPolynomial (Fin (d + 1)) (Polynomial ℂ)) (hp : P ≠ 0) :
    ∀ᶠ r : ℕ in atTop,
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom (r : ℂ))
        (fun k : Fin (d + 1) =>
          riemannZeta ((2 * (r + k.val) + 3 : ℕ) : ℂ)) P ≠ 0 := by
  filter_upwards [specialize_eventually_ne (pack_ne_zero hp)] with r hr
  rw [← pack_eval P r]
  exact hr

theorem OZDI_FIXED_ORDER_ZERO_finite (d : ℕ)
    (P : MvPolynomial (Fin (d + 1)) (Polynomial ℂ)) (hp : P ≠ 0) :
    {r : ℕ | MvPolynomial.eval₂Hom (Polynomial.evalRingHom (r : ℂ))
      (fun k : Fin (d + 1) =>
        riemannZeta ((2 * (r + k.val) + 3 : ℕ) : ℂ)) P = 0}.Finite := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (OZDI_FIXED_ORDER_ZERO d P hp)
  exact (Set.finite_lt_nat B).subset fun r hr => lt_of_not_ge fun h => hB r h hr

#print axioms OZDI_FIXED_ORDER_ZERO
#print axioms OZDI_FIXED_ORDER_ZERO_finite

end Secondgen.Admission

end
