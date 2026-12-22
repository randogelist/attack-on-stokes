import FRONTIER10C.Spine.Statements

/-! Arithmetic lemmas for the sampling and prime statements. -/

set_option autoImplicit false
namespace FRONTIER10C

/-- At the largest disputed factorial all smaller summands together
weigh less than a single copy of that factorial. -/
theorem smaller_sum_lt {D k : ℕ} (h : D < k) :
    D * Nat.factorial (k-1) < Nat.factorial k := by
  have he : k - 1 + 1 = k := by omega
  have hf := Nat.factorial_succ (k-1)
  rw [he] at hf
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos (k-1))).trans_eq hf.symm

theorem block_lt {a b L x y : ℕ} (hab : a < b) (hx : x < L) :
    a * L + x < b * L + y := by
  have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at h
  omega

theorem factorial_digit_unique {a b x y D k : ℕ} (h : D < k)
    (hx : x ≤ D * Nat.factorial (k-1)) (hy : y ≤ D * Nat.factorial (k-1))
    (he : a * Nat.factorial k + x = b * Nat.factorial k + y) :
    a = b ∧ x = y := by
  have hs := smaller_sum_lt h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim ((ne_of_lt (block_lt (y := y) hab (lt_of_le_of_lt hx hs))) he)
  · subst b
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · exact False.elim ((ne_of_lt (block_lt (y := x) hab (lt_of_le_of_lt hy hs))) he.symm)

theorem unitAt_ne_zero {q : ℚ} {p : ℕ} (hu : UnitAt q p) : q ≠ 0 := by
  intro h
  subst q
  exact hu.1 (by simp)

theorem unitAt_large {q : ℚ} {p : ℕ} (hq : q ≠ 0)
    (hn : q.num.natAbs < p) (hd : q.den < p) : UnitAt q p := by
  have hnum : q.num ≠ 0 := by
    intro hz
    have e := Rat.num_div_den q
    apply hq
    simpa [hz] using e.symm
  unfold UnitAt
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd]
  exact ⟨Int.natAbs_ne_zero.mpr hnum, q.den_pos.ne'⟩

/-- A nonzero positive-degree coefficient gives a witness larger than
any requested bound. This arithmetic step is valid for arbitrary series. -/
theorem arbitrarily_large_gates {H : Series} (hn : Nonconstant H) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ Gate H p := by
  obtain ⟨m, hm, hq⟩ := hn
  let q := PowerSeries.coeff m H
  obtain ⟨p, hp, hprime⟩ :=
    Nat.exists_infinite_primes (B + m + q.num.natAbs + q.den + 1)
  refine ⟨p, by omega, hprime, m, hm, by omega, ?_⟩
  exact unitAt_large (q := q) hq (by omega) (by omega)

theorem gate_iff_nonconstant (H : Series) :
    (∃ p : ℕ, Gate H p) ↔ Nonconstant H := by
  constructor
  · rintro ⟨p, _, m, hm, _, hu⟩
    exact ⟨m, hm, unitAt_ne_zero hu⟩
  · intro hn
    obtain ⟨p, _, hp⟩ := arbitrarily_large_gates hn 0
    exact ⟨p, hp⟩

end FRONTIER10C
