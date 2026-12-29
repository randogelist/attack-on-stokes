import McCranieP2Q2R.Spine.BX29
import McCranieP2Q2R.Spine.BX30
import Mathlib.Data.Finset.Card

/-! Consequences of BX29 and BX30 for actual prime solutions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace McCranieP2Q2R

variable {p q r k d : ℕ}

/-- Enumerate both coordinates by the divisor test. -/
def solutionPairs (p q : ℕ) : Finset (ℕ × ℕ) :=
  if 5 ≤ p ∧ Nat.Coprime (N p q) (S p q) then
    ((candidates p q).filter fun d =>
      Nat.Coprime (R p q d) (N p q) ∧ (R p q d).Prime).image fun d =>
        (K p q d, R p q d)
  else ∅

theorem mem_solutionPairs (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (k, r) ∈ solutionPairs p q ↔
      Odd k ∧ 1 < k ∧ r.Prime ∧ p ≠ r ∧ q ≠ r ∧
        IsHyperperfect k (p ^ 2 * q ^ 2 * r) := by
  constructor
  · intro hm
    unfold solutionPairs at hm
    by_cases hg : 5 ≤ p ∧ Nat.Coprime (N p q) (S p q)
    · rw [if_pos hg, Finset.mem_image] at hm
      obtain ⟨d, hd, he⟩ := hm
      obtain ⟨hcand, hc, hr⟩ := Finset.mem_filter.mp hd
      have a : Admissible p q := ⟨hp, hq, hg.1, hpq, hg.2⟩
      obtain ⟨ho, hk, hpr, hqr, hs⟩ := BX30_reverse a hcand hc hr
      have he1 : K p q d = k := congrArg Prod.fst he
      have he2 : R p q d = r := congrArg Prod.snd he
      rw [← he1, ← he2]
      exact ⟨ho, hk, hr, hpr, hqr, hs⟩
    · rw [if_neg hg] at hm
      simp at hm
  · rintro ⟨ho, hk, hr, hpr, hqr, hs⟩
    obtain ⟨a, hd, hK, hR, hc⟩ := BX30_forward ho hk hp hq hr hpq hpr hqr hs
    have hg : 5 ≤ p ∧ Nat.Coprime (N p q) (S p q) := ⟨a.five, a.cop⟩
    unfold solutionPairs
    rw [if_pos hg, Finset.mem_image]
    refine ⟨D p q k, Finset.mem_filter.mpr ⟨hd, ?_⟩, ?_⟩
    · rw [hR]
      exact ⟨hc, hr⟩
    · change (K p q (D p q k), R p q (D p q k)) = (k, r)
      rw [hK, hR]

theorem BX30_count (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (solutionPairs p q).card ≤ 3 ∧ (p ^ 2 ≤ q → (solutionPairs p q).card ≤ 2) := by
  by_cases hg : 5 ≤ p ∧ Nat.Coprime (N p q) (S p q)
  · have a : Admissible p q := ⟨hp, hq, hg.1, hpq, hg.2⟩
    have hle : (solutionPairs p q).card ≤ (candidates p q).card := by
      unfold solutionPairs
      rw [if_pos hg]
      exact le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    exact ⟨hle.trans (BX29_card a), fun ht => hle.trans (BX29_large_card a ht)⟩
  · unfold solutionPairs
    rw [if_neg hg]
    simp

theorem prime_mod_three_ne_zero {x : ℕ} (hx : x.Prime) (ht : 3 < x) :
    x % 3 ≠ 0 := by
  intro he
  have hd := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
  omega

theorem prime_square_mod_three {x : ℕ} (hx : x.Prime) (ht : 3 < x) :
    Nat.ModEq 3 (x ^ 2) 1 := by
  have hn := prime_mod_three_ne_zero hx ht
  rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h | h
  · have he : Nat.ModEq 3 x 1 := h
    exact (he.pow 2).trans (by decide)
  · have he : Nat.ModEq 3 x 2 := h
    exact (he.pow 2).trans (by decide)

theorem prime_square_mod_four {x : ℕ} (hx : x.Prime) (ht : 3 < x) :
    Nat.ModEq 4 (x ^ 2) 1 := by
  have hn := hx.eq_two_or_odd
  rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h | h
  · have he : Nat.ModEq 4 x 1 := h
    exact (he.pow 2).trans (by decide)
  · have he : Nat.ModEq 4 x 3 := h
    exact (he.pow 2).trans (by decide)

/-- If N is 1 and r is -1 modulo m, the two sides force m to divide 2. -/
theorem Balance.modulus_le_two (h : Balance p q k r) {m : ℕ}
    (hn : Nat.ModEq m (N p q) 1) (hr : m ∣ r + 1) : m ≤ 2 := by
  have hm := (hn.mul_right r).add_right 1
  rw [one_mul] at hm
  have hd : m ∣ N p q * r + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hr))
  have hl := Nat.dvd_mul_left_of_dvd hd (k + 1)
  have hs := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hr (S p q)) k
  have he : (k + 1) * (N p q * r + 1) = k * (S p q * (r + 1)) + 2 := by
    have := h.sigma_identity
    rw [mul_add (k + 1), mul_one]
    omega
  rw [he] at hl
  exact Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right hs).mpr hl)

/-- The mod-12 restriction follows from the equations, without adding it to CX. -/
theorem BX30_mod12 (a : Admissible p q) (hd : d ∈ candidates p q)
    (hr : (R p q d).Prime) : R p q d % 12 = 1 := by
  obtain ⟨_, hk, f⟩ := BX28 a hd
  have hkr := f.k_lt_r
  have hp3 : 3 < p := lt_of_lt_of_le (by decide) a.five
  have hq3 := lt_trans hp3 a.lt
  have hr3 : 3 < R p q d := by omega
  have hn3 : Nat.ModEq 3 (N p q) 1 :=
    (prime_square_mod_three a.hp hp3).mul (prime_square_mod_three a.hq hq3)
  have hn4 : Nat.ModEq 4 (N p q) 1 :=
    (prime_square_mod_four a.hp hp3).mul (prime_square_mod_four a.hq hq3)
  have h3 : (R p q d + 1) % 3 ≠ 0 := by
    intro he
    have := f.balance.modulus_le_two hn3 (Nat.dvd_of_mod_eq_zero he)
    omega
  have h4 : (R p q d + 1) % 4 ≠ 0 := by
    intro he
    have := f.balance.modulus_le_two hn4 (Nat.dvd_of_mod_eq_zero he)
    omega
  have hm := prime_mod_three_ne_zero hr hr3
  have ho := hr.eq_two_or_odd
  have hmod3 : R p q d % 3 = 1 := by
    rcases (by omega : R p q d % 3 = 1 ∨ R p q d % 3 = 2) with he | he
    · exact he
    · exfalso
      apply h3
      rw [Nat.add_mod, he] <;> decide
  have hmod4 : R p q d % 4 = 1 := by
    rcases (by omega : R p q d % 4 = 1 ∨ R p q d % 4 = 3) with he | he
    · exact he
    · exfalso
      apply h4
      rw [Nat.add_mod, he] <;> decide
  exact (Nat.modEq_and_modEq_iff_modEq_mul (a := R p q d) (b := 1)
    (by decide : Nat.Coprime 3 4)).mp ⟨hmod3, hmod4⟩

end McCranieP2Q2R
