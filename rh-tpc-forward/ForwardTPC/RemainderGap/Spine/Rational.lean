import ForwardTPC.RemainderGap.Spine.Criterion

/-!
# Finite tests with rational arithmetic
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The harmonic block weight computed in ℚ. -/
def rationalHBlock (n : ℕ) : ℚ := harmonic (n^2) - harmonic n

/-- Use the very same prime starts and the strict large-divisor cutoff. -/
def rationalR (X : ℕ) : ℚ :=
  ∑ p ∈ starts X, rationalHBlock p * ∑ d ∈ largeDivisors X p,
    ((ArithmeticFunction.moebius d : ℤ) : ℚ) * rationalHBlock d

/-- The finite odd-prime product includes the factor at 2. -/
def rationalTwinFactor (X : ℕ) : ℚ :=
  2 * ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℚ) - 1)^2)

theorem cast_rationalHBlock (n : ℕ) : (rationalHBlock n : ℝ) = h n := by
  rw [rationalHBlock, Rat.cast_sub, h, H_eq, H_eq]

theorem cast_rationalR (X : ℕ) : (rationalR X : ℝ) = R X := by
  simp only [rationalR, R, mob, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    cast_rationalHBlock]

theorem cast_rationalTwinFactor (X : ℕ) : (rationalTwinFactor X : ℝ) = twinFactor X := by
  unfold rationalTwinFactor twinFactor
  push_cast <;> rfl

/-- Every fixed (m, X) test is a comparison of rational numbers.
The same m must work for all lower bounds N. -/
def RationalRemainderSaving : Prop :=
  ∃ m : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    rationalR X ≤ (rationalTwinFactor X - 1 / ((m : ℚ) + 1)) * (X : ℚ)

theorem finite_test_iff_rational (m X : ℕ) :
    R X ≤ (twinFactor X - 1 / ((m : ℝ) + 1)) * (X : ℝ) ↔
    rationalR X ≤ (rationalTwinFactor X - 1 / ((m : ℚ) + 1)) * (X : ℚ) := by
  rw [← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_add,
    Rat.cast_natCast, cast_rationalR, cast_rationalTwinFactor]

theorem finite_iff_rational : FiniteRemainderSaving ↔ RationalRemainderSaving := by
  unfold FiniteRemainderSaving RationalRemainderSaving
  simp only [finite_test_iff_rational] <;> rfl

theorem rhRemainderGap_iff_rational :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → RationalRemainderSaving) :=
  rhRemainderGap_iff_finite.trans
    ⟨fun h hrh => finite_iff_rational.mp (h hrh),
      fun h hrh => finite_iff_rational.mpr (h hrh)⟩

end AttackOnTPC.RHTPC
end
