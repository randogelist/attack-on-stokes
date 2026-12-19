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
open scoped Topology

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

/-- A criterion using only finite sums of 2^n terms. The shift is fixed
before the test is chosen. The cutoff on n can depend on that test. -/
theorem OZDI_FIXED_SHIFT_iff_dyadic (r : ℕ) :
    AlgebraicIndependent ℚ (fun k : ℕ => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ)) ↔
      ∀ p : MvPolynomial ℕ ℚ, p ≠ 0 → ∀ᶠ n : ℕ in atTop,
        1 < (2 : ℝ)^n * ‖MvPolynomial.aeval (numericalInput r n) p‖ := by
  refine (independent_iff_test_nonzero r).trans ?_
  constructor
  · intro h p hp
    have ht : Tendsto (fun n => MvPolynomial.aeval (numericalInput r n) p)
        atTop (𝓝 (test p r)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (numerical_approx r p)
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    filter_upwards [(ht.norm.pos_mul_atTop (norm_pos_iff.mpr (h p hp)) hpow).eventually
      (eventually_gt_atTop 1)] with n hn
    rw [mul_comm]
    exact hn
  · intro h p hp hz
    have ht := numerical_approx r p
    simp only [hz, sub_zero] at ht
    obtain ⟨n, hlo, hhi⟩ := ((h p hp).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    exact lt_asymm hlo hhi

#print axioms OZDI_FIXED_SHIFT_iff_uniform
#print axioms OZDI_ONE_FIXED_SHIFT_iff_bounded
#print axioms OZDI_FIXED_SHIFT_of_growth
#print axioms OZDI_ONE_FIXED_SHIFT_iff_growth
#print axioms OZDI_FIXED_SHIFT_iff_dyadic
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
