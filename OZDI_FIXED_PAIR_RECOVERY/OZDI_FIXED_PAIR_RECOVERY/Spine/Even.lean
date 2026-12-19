import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Even values over the fixed square of π

Euler's formula involves a rational Bernoulli number and an even power of π.
An automorphism fixing the square therefore fixes each positive even value.
-/

namespace OZDI.FixedPair

theorem pi_sq_pow_fixed (σ : ℂ ≃+* ℂ)
    (h : σ ((Real.pi : ℂ)^2) = (Real.pi : ℂ)^2) (j : ℕ) :
    σ (((Real.pi : ℂ)^2)^j) = ((Real.pi : ℂ)^2)^j := by
  rw [map_pow, h]

theorem pi_even_pow_fixed (σ : ℂ ≃+* ℂ)
    (h : σ ((Real.pi : ℂ)^2) = (Real.pi : ℂ)^2) (j : ℕ) :
    σ ((Real.pi : ℂ)^(2 * j)) = (Real.pi : ℂ)^(2 * j) := by
  rw [pow_mul, pi_sq_pow_fixed σ h j]

theorem even_fixed (σ : ℂ ≃+* ℂ)
    (h : σ ((Real.pi : ℂ)^2) = (Real.pi : ℂ)^2) (j : ℕ) (hj : 0 < j) :
    σ (riemannZeta ((2 * j : ℕ) : ℂ)) = riemannZeta ((2 * j : ℕ) : ℂ) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hj.ne',
    map_div₀, map_mul, map_mul, map_mul, pi_even_pow_fixed σ h j]
  simp only [map_pow, map_neg, map_one, map_ofNat, map_ratCast, map_natCast]

end OZDI.FixedPair
