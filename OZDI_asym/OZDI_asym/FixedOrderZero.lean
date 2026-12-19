import OZDI_asym.FixedOrderZero.Leading
import OZDI_asym.FixedOrderZero.Transport
import OZDI_asym.FixedOrderZero.Uniform
import OZDI_asym.FixedOrderZero.Growth

/-!
# Numerical independence at a fixed shift and difference transcendence

The numerical statement concerns all rational polynomials at the same
shift. Its criteria below are equivalences. The growth estimate needed
to prove that such a shift exists remains an open input.

A polynomial relation with coefficients in ℂ(T) can be multiplied by a
common nonzero denominator in ℂ[T]. We prove the resulting polynomial
test nonzero at all sufficiently large shifts. The threshold may depend
on the polynomial, and the theorem makes no claim of independence of
the numerical constants at a single shift.
-/

noncomputable section

namespace Secondgen.Admission

open Filter OZDIAsym.FixedOrderZero

/-- The numerical target. One shift must work for all polynomials and all
finite sets of coordinates, with no cutoff on degree or height. -/
def OZDI_ONE_FIXED_SHIFT : Prop :=
  ∃ r : ℕ, AlgebraicIndependent ℚ
    (fun k : ℕ => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ))

/-- The right hand side is a single uniform bound over all rational tests. -/
theorem OZDI_FIXED_SHIFT_iff_uniform (r : ℕ) :
    AlgebraicIndependent ℚ (fun k : ℕ => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ)) ↔
      UniformZeroBound r :=
  numerical_iff_uniform r

theorem OZDI_ONE_FIXED_SHIFT_iff_bounded :
    OZDI_ONE_FIXED_SHIFT ↔ ∃ b : ℕ, UniformZeroBound b :=
  exists_congr numerical_iff_uniform

/-- The subexponential growth condition tests only order zero and only
the tail beginning at this fixed shift. It is an explicit hypothesis. -/
theorem OZDI_FIXED_SHIFT_of_growth (r : ℕ)
    (hg : HasSubexponentialGrowth (numericalGrowth r)) :
    AlgebraicIndependent ℚ (fun k : ℕ => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ)) :=
  (numerical_iff_growth r).mpr hg

theorem OZDI_ONE_FIXED_SHIFT_iff_growth :
    OZDI_ONE_FIXED_SHIFT ↔ ∃ r : ℕ, HasSubexponentialGrowth (numericalGrowth r) :=
  exists_congr numerical_iff_growth

#print axioms OZDI_FIXED_SHIFT_iff_uniform
#print axioms OZDI_ONE_FIXED_SHIFT_iff_bounded
#print axioms OZDI_FIXED_SHIFT_of_growth
#print axioms OZDI_ONE_FIXED_SHIFT_iff_growth
#print axioms numerical_iff_return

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
