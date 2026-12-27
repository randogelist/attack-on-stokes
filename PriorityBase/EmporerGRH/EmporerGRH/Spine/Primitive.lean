import Statements

/-! Primitive descent in the open strip. Only the definitions in Statements
and mathlib's analytic continuation identity for change of level are used. -/

set_option autoImplicit false

namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

open DirichletCharacter

/-- An Euler factor lost on raising the level cannot introduce a zero
anywhere in the open right half-plane. -/
theorem removed_factor_ne_zero {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)
  have ht : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)).trans_lt hn
  apply sub_ne_zero.mpr
  intro he
  rw [← he, norm_one] at ht
  exact lt_irrefl _ ht

/-- Positive real part suffices, subject to the regularity condition in
the change-of-level formula. The exception at 1 matters for principal characters. -/
theorem changeLevel_zero_iff {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re)
    (hreg : χ ≠ 1 ∨ s ≠ 1) :
    LFunction (changeLevel hMN χ) s = 0 ↔ LFunction χ s = 0 := by
  have hp : (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p h
    exact removed_factor_ne_zero χ (Nat.prime_of_mem_primeFactors h) hs
  rw [LFunction_changeLevel hMN χ hreg, mul_eq_zero, or_iff_left hp]

/-- Every strip zero descends to the primitive inducing character.
This equivalence makes no assumption that either line assertion holds. -/
theorem full_iff_primitive : DirichletLZerosOnLine ↔ PrimitiveDirichletLZerosOnLine := by
  constructor
  · intro h N inst χ _ s hs ht hz
    exact h N χ s hs ht hz
  · intro h N inst χ s hs ht hz
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hne : s ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at ht
      exact lt_irrefl _ ht
    apply h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs ht
    apply (changeLevel_zero_iff χ.conductor_dvd_level χ.primitiveCharacter hs (Or.inr hne)).mp
    rw [χ.changeLevel_primitiveCharacter]
    exact hz

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
