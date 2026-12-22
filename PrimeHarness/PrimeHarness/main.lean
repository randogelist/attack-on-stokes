import PrimeHarness.Spine.Bridge

/-!
# PrimeHarness

The first endpoint concerns any proposition and a harness that characterizes it.
The next endpoints instantiate it for arbitrary real inputs using two families
of integer polynomials. A finite accepted certificate proves a single level.
The universal statement quantifies over all levels, including the empty level 0.
-/
set_option autoImplicit false

namespace PrimeHarness

/-- One prime works at every level exactly when the represented goal holds. -/
theorem harness_iff {Goal : Prop} (H : Harness) (A : Characterizes H Goal) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue H.check p d) ↔ Goal :=
  A.one_prime_iff

/-- A certificate can give just the exponent at each level, with the base fixed. -/
theorem certificates_iff {Goal : Prop} (H : Harness) (A : Characterizes H Goal)
    {p : ℕ} (hp : Nat.Prime p) :
    (∀ d : ℕ, ∃ k : ℕ, verify H.check p d k = true) ↔ Goal := by
  refine Iff.trans ?_ (A.fixed_base_iff hp.two_le)
  exact forall_congr' fun d => (halts_iff_verified H.check hp d).symm

/-- The nonnegative simplex with coefficient sum at most d. -/
theorem transcendental_iff (x : ℝ) (R : Rounding (massValue x)) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue R.test p d) ↔ Transcendental ℤ x :=
  (mass_characterizes R).one_prime_iff

theorem base_two_iff (x : ℝ) (R : Rounding (massValue x)) :
    (∀ d : ℕ, HaltsTrue R.test 2 d) ↔ Transcendental ℤ x :=
  (mass_characterizes R).fixed_base_iff (p := 2) le_rfl

theorem prime_per_level_iff (x : ℝ) (R : Rounding (massValue x)) :
    (∀ d : ℕ, ∃ p : ℕ, Nat.Prime p ∧ R.test d p = true) ↔ Transcendental ℤ x :=
  (mass_characterizes R).prime_each_iff

theorem prime_input_iff (x : ℝ) (R : Rounding (massValue x)) :
    (∀ D : ℕ, ∃ p : ℕ, D ≤ primeLevel p ∧ primeInput R.test p = true) ↔
      Transcendental ℤ x :=
  (mass_characterizes R).prime_input_iff

/-- The failure alternative is uniform over all moduli above a level threshold. -/
theorem algebraic_failure (x : ℝ) (R : Rounding (massValue x))
    (h : IsAlgebraic ℤ x) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ M : ℕ, R.test d M = false :=
  (mass_characterizes R).persistent_failure (fun ht => ht h)

/-- The signed coefficient box supplies a different finite test for the same goal. -/
theorem signed_box_iff (x : ℝ) (R : Rounding (polyValue x)) :
    OnePrime R.test ↔ Transcendental ℤ x :=
  (box_characterizes R).one_prime_iff

/-- With an integer approximation provider the caller supplies no gap proofs. -/
theorem enclosure_iff (x : ℝ) (E : Enclosure (massValue x)) :
    (∀ d : ℕ, ∃ k : ℕ, verify E.rounding.test 2 d k = true) ↔ Transcendental ℤ x :=
  certificates_iff E.rounding.harness (mass_characterizes E.rounding) Nat.prime_two

/-- A theorem for every real, using a noncomputable reference model. -/
theorem reference_iff (x : ℝ) :
    OnePrime (nearest (massValue x)).test ↔ Transcendental ℤ x :=
  PrimeHarness.transcendental_iff x (nearest (massValue x))

end PrimeHarness
