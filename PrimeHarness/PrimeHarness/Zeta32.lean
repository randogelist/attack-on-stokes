import PrimeHarness.main
import PrimeHarness.Spine.OnePrimePowers

/-!
# One prime for all levels at ζ(3/2)

WX01 is the witness proposition. The theorems below identify it with
successful search and with transcendence. They do not assert WX01.
The reference test C rounds real numbers via the floor function.
-/
set_option autoImplicit false

namespace PrimeHarness.Zeta32

/-- The n = 0 term is zero in Lean. -/
noncomputable def Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)

noncomputable def y : ℝ := Z - 1

def Goal : Prop := Transcendental ℚ (riemannZeta (3 / 2 : ℂ))

theorem cast_Z : (Z : ℂ) = riemannZeta (3 / 2 : ℂ) := by
  have hs : (1 : ℝ) < ((↑(3 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    norm_num
  have he : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [← he, zeta_eq_tsum_one_div_nat_cpow hs]
  simp only [Z, one_div, Complex.ofReal_tsum, Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Shift the input, clear rational denominators and use the real embedding. -/
theorem shifted_iff : Transcendental ℤ y ↔ Goal := by
  have shift : IsAlgebraic ℤ (Z - 1) ↔ IsAlgebraic ℤ Z := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using h.add (isAlgebraic_one : IsAlgebraic ℤ (1 : ℝ))
    · exact fun h => h.sub isAlgebraic_one
  unfold Goal
  rw [← cast_Z]
  change Transcendental ℤ (Z - 1) ↔ Transcendental ℚ (algebraMap ℝ ℂ Z)
  rw [transcendental_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective]
  exact not_congr (shift.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := Z)))

/-- Exact reference test on the nonnegative coefficient simplex at y = Z - 1. -/
noncomputable def C : Test := (nearest (massValue y)).test

/-- A single prime must serve all levels. The exponent is chosen per level. -/
def WX01 : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true

/-- The two formulations use the same test and the same prime. -/
theorem powers_iff_halts :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true) ↔
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue C p d) :=
  one_prime_powers_iff_halts C

/-- The same reduction works with any certified rounding of this family. -/
theorem rounding_iff (R : Rounding (massValue y)) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue R.test p d) ↔
      Transcendental ℚ (riemannZeta (3 / 2 : ℂ)) :=
  (PrimeHarness.transcendental_iff y R).trans shifted_iff

/-- Search formulation of the specialization, without an enclosure hypothesis. -/
theorem one_prime_iff :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue C p d) ↔
      Transcendental ℚ (riemannZeta (3 / 2 : ℂ)) :=
  rounding_iff (nearest (massValue y))

/-- Prime-power certificate formulation with the quantifiers displayed. -/
theorem prime_powers_iff :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true) ↔
      Transcendental ℚ (riemannZeta (3 / 2 : ℂ)) :=
  powers_iff_halts.trans one_prime_iff

theorem wx01_iff : WX01 ↔ Transcendental ℚ (riemannZeta (3 / 2 : ℂ)) :=
  prime_powers_iff

theorem of_wx01 (h : WX01) : Transcendental ℚ (riemannZeta (3 / 2 : ℂ)) :=
  wx01_iff.mp h

end PrimeHarness.Zeta32

#print axioms PrimeHarness.one_prime_powers_iff_halts
#print axioms PrimeHarness.Zeta32.one_prime_iff
#print axioms PrimeHarness.Zeta32.prime_powers_iff
