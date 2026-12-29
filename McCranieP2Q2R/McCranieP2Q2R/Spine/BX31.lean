import McCranieP2Q2R.Spine.BX30

/-! BX31. Only the forward implication takes the divisor-compositeness CX.
The reverse implication establishes the exact strength of that hypothesis.
-/

set_option autoImplicit false

namespace McCranieP2Q2R

theorem factors_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b := by
  obtain ⟨a, b, ha, hb, he⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
  have ha2 : 2 ≤ a := by
    by_contra ht
    rcases (by omega : a = 0 ∨ a = 1) with hz | hu
    · rw [hz, zero_mul] at he
      omega
    · rw [hu, one_mul] at he
      omega
  have hb2 : 2 ≤ b := by
    by_contra ht
    rcases (by omega : b = 0 ∨ b = 1) with hz | hu
    · rw [hz, mul_zero] at he
      omega
    · rw [hu, mul_one] at he
      omega
  exact ⟨a, b, ha2, hb2, he.symm⟩

/-- (65). No input about the remainder or finite searches occurs here. -/
theorem BX31_forward (cx : CX_P2Q2R_DIVISOR_COMPOSITE) : P2Q2R_EXCLUSION := by
  intro k p q r ho hk hp hq hr hpq hpr hqr hs
  obtain ⟨a, d, hd, hc, hprime⟩ :=
    (BX30 hp hq hpq).mp ⟨k, r, ho, hk, hr, hpr, hqr, hs⟩
  obtain ⟨x, y, hx, hy, he⟩ := cx p q a d hd hc
  exact Nat.not_prime_of_mul_eq he.symm (by omega) (by omega) hprime

theorem BX31_reverse (ex : P2Q2R_EXCLUSION) : CX_P2Q2R_DIVISOR_COMPOSITE := by
  intro p q a d hd hc
  have hk := (BX28 a hd).2.1
  have hr := (BX28 a hd).2.2.k_lt_r
  apply factors_of_not_prime (by omega : 2 ≤ R p q d)
  intro hprime
  obtain ⟨ho, hk', hpr, hqr, hs⟩ := BX30_reverse a hd hc hprime
  exact ex (K p q d) p q (R p q d) ho hk' a.hp a.hq hprime a.lt hpr hqr hs

/-- (74). Neither direction needs a further conjecture. -/
theorem BX31 : P2Q2R_EXCLUSION ↔ CX_P2Q2R_DIVISOR_COMPOSITE :=
  ⟨BX31_reverse, BX31_forward⟩

end McCranieP2Q2R
