import Mathlib

/-!
The transcendence input is a proposition, so no extra axiom is installed.
For the three columns, rational independence is expressed by uniqueness
of natural linear combinations. Clear denominators in a rational relation
and separate positive and negative terms to recover this formulation.
-/

namespace SO3Transfer.Twist

set_option autoImplicit false
noncomputable section

/-- Rational independence of three logarithms in additive form. -/
def IndependentTriple (x y z : ℂ) : Prop :=
  ∀ a b c d e f : ℕ,
    (a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * z =
      (d : ℂ) * x + (e : ℂ) * y + (f : ℂ) * z →
    a = d ∧ b = e ∧ c = f

/-- Classical six exponentials theorem, in contrapositive form.
When all six entries are algebraic, the two row multipliers are
rationally dependent. The case u = 0 would already be dependent. -/
def SixExponentials : Prop :=
  ∀ x y z u v : ℂ, IndependentTriple x y z → u ≠ 0 →
    IsAlgebraic ℚ (Complex.exp (x * u)) →
    IsAlgebraic ℚ (Complex.exp (y * u)) →
    IsAlgebraic ℚ (Complex.exp (z * u)) →
    IsAlgebraic ℚ (Complex.exp (x * v)) →
    IsAlgebraic ℚ (Complex.exp (y * v)) →
    IsAlgebraic ℚ (Complex.exp (z * v)) →
    ∃ t : ℚ, v = (t : ℂ) * u

/-- Only the case of three positive rational primes is needed. -/
def ThreePrimeInput : Prop :=
  ∀ (s : ℂ) (p q r : ℕ), p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r →
    IsAlgebraic ℚ ((p : ℂ) ^ s) →
    IsAlgebraic ℚ ((q : ℂ) ^ s) →
    IsAlgebraic ℚ ((r : ℂ) ^ s) →
    ∃ t : ℚ, s = (t : ℂ)

private theorem triple_factorization {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (a b c : ℕ) :
    (p ^ a * q ^ b * r ^ c).factorization =
      Finsupp.single p a + Finsupp.single q b + Finsupp.single r c := by
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero a hp.ne_zero)
    (pow_ne_zero b hq.ne_zero)) (pow_ne_zero c hr.ne_zero),
    Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow, hr.factorization_pow]

theorem prime_logs_independent {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IndependentTriple (Complex.log (p : ℂ)) (Complex.log (q : ℂ))
      (Complex.log (r : ℂ)) := by
  intro a b c d e f h
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have he := congrArg Complex.exp h
  simp only [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hp0,
    Complex.exp_log hq0, Complex.exp_log hr0] at he
  have hn : p ^ a * q ^ b * r ^ c = p ^ d * q ^ e * r ^ f := by
    exact_mod_cast he
  have hf := congrArg Nat.factorization hn
  rw [triple_factorization hp hq hr a b c, triple_factorization hp hq hr d e f] at hf
  have hit (k : ℕ) := congrArg (fun t : ℕ →₀ ℕ => t k) hf
  refine ⟨?_, ?_, ?_⟩
  · simpa [Finsupp.single_apply, Ne.symm hpq, Ne.symm hpr] using hit p
  · simpa [Finsupp.single_apply, hpq, Ne.symm hqr] using hit q
  · simpa [Finsupp.single_apply, hpr, hqr] using hit r

private theorem exp_log_prime_one {p : ℕ} (hp : p.Prime) :
    IsAlgebraic ℚ (Complex.exp (Complex.log (p : ℂ) * 1)) := by
  rw [mul_one, Complex.exp_log (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact isAlgebraic_natCast p

theorem threePrime_of_sixExponentials (h : SixExponentials) : ThreePrimeInput := by
  intro s p q r hp hq hr hpq hpr hqr ap aq ar
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)] at ap
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero)] at aq
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hr.ne_zero)] at ar
  obtain ⟨t, ht⟩ := h _ _ _ 1 s (prime_logs_independent hp hq hr hpq hpr hqr)
    one_ne_zero (exp_log_prime_one hp) (exp_log_prime_one hq)
    (exp_log_prime_one hr) ap aq ar
  exact ⟨t, by simpa only [mul_one] using ht⟩

theorem rational_of_infinite (h : ThreePrimeInput) (s : ℂ)
    (hi : {p : ℕ | p.Prime ∧ IsAlgebraic ℚ ((p : ℂ) ^ s)}.Infinite) :
    ∃ t : ℚ, s = (t : ℂ) := by
  obtain ⟨p, hp, ap⟩ := hi.nonempty
  obtain ⟨q, ⟨hq, aq⟩, hq'⟩ := hi.exists_notMem_finite (Set.finite_singleton p)
  obtain ⟨r, ⟨hr, ar⟩, hr'⟩ := hi.exists_notMem_finite ((Set.finite_singleton q).insert p)
  have hpq : p ≠ q := fun e => hq' (Set.mem_singleton_iff.mpr e.symm)
  have hpr : p ≠ r := fun e => hr' (Set.mem_insert_iff.mpr (Or.inl e.symm))
  have hqr : q ≠ r := fun e => hr' (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr e.symm))
  exact h s p q r hp hq hr hpq hpr hqr ap aq ar

end
end SO3Transfer.Twist
