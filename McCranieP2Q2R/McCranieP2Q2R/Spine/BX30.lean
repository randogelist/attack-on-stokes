import McCranieP2Q2R.Spine.BX28
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum

/-! BX30. Relate the reconstructed values to the proper-divisor equation.
No ordering is imposed on the prime of exponent one.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace McCranieP2Q2R

variable {p q r k d : ℕ}

open ArithmeticFunction in
theorem prime_square_sum (hp : p.Prime) :
    (∑ i ∈ (p ^ 2).divisors, i) = p ^ 2 + p + 1 := by
  rw [← sigma_one_apply, sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ] <;> ring

open ArithmeticFunction in
theorem prime_sum (hr : r.Prime) : (∑ i ∈ r.divisors, i) = r + 1 := by
  have hs := sigma_one_apply_prime_pow (i := 1) hr
  rw [pow_one] at hs
  rw [← sigma_one_apply, hs]
  norm_num [Finset.sum_range_succ] <;> ring

theorem sigma_shape (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∑ i ∈ (N p q * r).divisors, i) = S p q * (r + 1) := by
  have h1 := Nat.coprime_pow_primes 2 2 hp hq hpq.ne
  have h2 := ((Nat.coprime_primes hp hr).mpr hpr).pow_left 2
  have h3 := ((Nat.coprime_primes hq hr).mpr hqr).pow_left 2
  unfold N S
  rw [(h2.mul_left h3).sum_divisors_mul, h1.sum_divisors_mul,
    prime_square_sum hp, prime_square_sum hq, prime_sum hr]

theorem proper_sum (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∑ i ∈ (N p q * r).properDivisors, i) - 1 = E p q * r + F p q := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := N p q * r)
  rw [sigma_shape hp hq hr hpq hpr hqr, S_mul] at hs
  omega

theorem hyperperfect_iff_balance (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsHyperperfect k (N p q * r) ↔ Balance p q k r := by
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp.one_lt
  have hq2 := Nat.one_le_pow 2 q hq.pos
  have hN : 1 < N p q :=
    Nat.mul_lt_mul_of_lt_of_le hp2 hq2 (by omega)
  have hr1 : 1 ≤ r := hr.pos
  have hn : 1 < N p q * r :=
    Nat.mul_lt_mul_of_lt_of_le hN hr1 hr.pos
  unfold IsHyperperfect Balance
  rw [proper_sum hp hq hr hpq hpr hqr]
  exact ⟨fun h => h.2.2, fun h => ⟨hk, hn, h⟩⟩

theorem p_dvd_N (p q : ℕ) : p ∣ N p q := by
  unfold N
  rw [pow_two]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right p p) _

theorem q_dvd_N (p q : ℕ) : q ∣ N p q := by
  unfold N
  rw [pow_two q]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right q q) _

theorem Balance.sigma_identity (h : Balance p q k r) :
    k * (S p q * (r + 1)) + 1 = (k + 1) * (N p q * r) + k := by
  unfold Balance at h
  rw [S_mul, h]
  ring

theorem Balance.not_dvd_S (h : Balance p q k r) (hk : 1 < k) {x : ℕ}
    (hx : k < x) (hN : x ∣ N p q) : ¬ x ∣ S p q := by
  intro hS
  have hL := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hS (r + 1)) k
  have hR := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hN r) (k + 1)
  have hsub := Nat.dvd_sub hL hR
  have he := h.sigma_identity
  have hd : k * (S p q * (r + 1)) - (k + 1) * (N p q * r) = k - 1 := by omega
  rw [hd] at hsub
  have hm := Nat.le_of_dvd (by omega : 0 < k - 1) hsub
  omega

theorem Balance.admissible (h : Balance p q k r) (hk3 : 3 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Admissible p q := by
  have hk : 1 < k := by omega
  have hkp := h.toFactorData.k_lt_p hp.pos
  have hpn := h.not_dvd_S hk hkp (p_dvd_N p q)
  have hqn := h.not_dvd_S hk (lt_trans hkp hpq) (q_dvd_N p q)
  have hcp := (hp.coprime_iff_not_dvd.mpr hpn).pow_left 2
  have hcq := (hq.coprime_iff_not_dvd.mpr hqn).pow_left 2
  have hp5 : 5 ≤ p := by
    have := hp.eq_two_or_odd
    omega
  exact ⟨hp, hq, hp5, hpq, hcp.mul_left hcq⟩

/-- All solutions produce candidates. The recovered prime is coprime to N. -/
theorem BX30_forward (ho : Odd k) (hk : 1 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hs : IsHyperperfect k (p ^ 2 * q ^ 2 * r)) :
    Admissible p q ∧ D p q k ∈ candidates p q ∧
      K p q (D p q k) = k ∧ R p q (D p q k) = r ∧ Nat.Coprime r (N p q) := by
  have hk3 : 3 ≤ k := by
    have := Nat.odd_iff.mp ho
    omega
  have h := (hyperperfect_iff_balance (by omega : 0 < k) hp hq hr hpq hpr hqr).mp hs
  obtain ⟨hm, hK, hR⟩ := BX28_reverse ho hk3 h
  have cp := ((Nat.coprime_primes hp hr).mpr hpr).pow_left 2
  have cq := ((Nat.coprime_primes hq hr).mpr hqr).pow_left 2
  exact ⟨h.admissible hk3 hp hq hpq, hm, hK, hR, (cp.mul_left cq).symm⟩

/-- No spurious prime candidate survives the coprimality test. -/
theorem BX30_reverse (a : Admissible p q) (hd : d ∈ candidates p q)
    (hc : Nat.Coprime (R p q d) (N p q)) (hr : (R p q d).Prime) :
    Odd (K p q d) ∧ 1 < K p q d ∧ p ≠ R p q d ∧ q ≠ R p q d ∧
      IsHyperperfect (K p q d) (p ^ 2 * q ^ 2 * R p q d) := by
  obtain ⟨ho, hk, f⟩ := BX28 a hd
  have hnd := hr.coprime_iff_not_dvd.mp hc
  have hpr : p ≠ R p q d := by
    intro he
    apply hnd
    rw [← he]
    exact p_dvd_N p q
  have hqr : q ≠ R p q d := by
    intro he
    apply hnd
    rw [← he]
    exact q_dvd_N p q
  refine ⟨ho, by omega, hpr, hqr, ?_⟩
  exact (hyperperfect_iff_balance (by omega : 0 < K p q d)
    a.hp a.hq hr a.lt hpr hqr).mpr f.balance

/-- Fixed-pair version of the correspondence, including inadmissible pairs. -/
theorem BX30 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∃ k r : ℕ, Odd k ∧ 1 < k ∧ r.Prime ∧ p ≠ r ∧ q ≠ r ∧
      IsHyperperfect k (p ^ 2 * q ^ 2 * r)) ↔
    Admissible p q ∧ ∃ d ∈ candidates p q,
      Nat.Coprime (R p q d) (N p q) ∧ (R p q d).Prime := by
  constructor
  · rintro ⟨k, r, ho, hk, hr, hpr, hqr, hs⟩
    obtain ⟨a, hd, _, hR, hc⟩ := BX30_forward ho hk hp hq hr hpq hpr hqr hs
    refine ⟨a, D p q k, hd, ?_⟩
    rw [hR]
    exact ⟨hc, hr⟩
  · rintro ⟨a, d, hd, hc, hr⟩
    obtain ⟨ho, hk, hpr, hqr, hs⟩ := BX30_reverse a hd hc hr
    exact ⟨K p q d, R p q d, ho, hk, hr, hpr, hqr, hs⟩

end McCranieP2Q2R
