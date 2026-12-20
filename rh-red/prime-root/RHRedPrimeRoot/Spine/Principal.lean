import Mathlib
import RHRedPrimeRoot.Spine.Convolution

/-!
The principal character contributes log N with bounded error. The floor
identity and Chebyshev's upper bound suffice. The primes dividing the
fixed modulus contribute only finitely many geometric series.
-/

namespace RHRedPrimeRoot
open ArithmeticFunction Finset

/-- Count each divisor once for every multiple up to N. -/
private theorem log_sum_via_divisors (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) =
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d :=
      sum_congr rfl fun _ _ => vonMangoldt_sum.symm
    _ = ∑ d ∈ Icc 1 N, ∑ _m ∈ Icc 1 (N / d), Λ d :=
      divisor_swap N (fun d _ => Λ d)
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      simp [Nat.card_Icc, mul_comm]

/-- The logarithm gains at most 1/n at each positive integer.
Multiplication by n also covers the initial step from zero. -/
private theorem log_increment (n : ℕ) :
    (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp hn0)
  rw [Real.log_div hp.ne' hn0.ne'] at h
  have hmul : (Real.log ((n : ℝ) + 1) - Real.log n + 1) * (n : ℝ) ≤ (n : ℝ) + 1 :=
    (le_div_iff₀ hn0).mp (by linarith only [h])
  linarith only [hmul]

/-- Sum the one-step estimate for the lower bound. Monotonicity gives the upper bound. -/
private theorem log_sum_bounds (N : ℕ) :
    (N : ℝ) * Real.log (N : ℝ) - N ≤ (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) ∧
    (∑ n ∈ Icc 1 N, Real.log (n : ℝ)) ≤ N * Real.log (N : ℝ) := by
  constructor
  · induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_eq_add_one, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith only [ih, log_increment n]
  · calc
      _ ≤ ∑ _n ∈ Icc 1 N, Real.log (N : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        exact Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
          (Nat.cast_le.mpr (mem_Icc.mp hn).2)
      _ = _ := by simp [Nat.card_Icc]

/-- Rounding N/d loses at most one copy of each von Mangoldt weight. -/
private theorem weighted_floor (N d : ℕ) (hd : 0 < d) :
    Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * (Λ d / (d : ℝ)) ∧
    (N : ℝ) * (Λ d / (d : ℝ)) ≤ Λ d * ((N / d : ℕ) : ℝ) + Λ d := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv : ((N % d : ℕ) : ℝ) + (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  have hlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ hd0]
    linarith [show (0 : ℝ) ≤ (N % d : ℕ) from Nat.cast_nonneg _]
  have hhi : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hd0]
    linarith [show ((N % d : ℕ) : ℝ) < d from Nat.cast_lt.mpr (Nat.mod_lt N hd)]
  rw [show (N : ℝ) * (Λ d / (d : ℝ)) = Λ d * ((N : ℝ) / d) by ring]
  refine ⟨mul_le_mul_of_nonneg_left hlo vonMangoldt_nonneg, ?_⟩
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hhi (vonMangoldt_nonneg (n := d))

private theorem unrestricted_harmonic (N : ℕ) :
    Real.log (N : ℝ) - 1 ≤ (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) ∧
    (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) ≤ Real.log (N : ℝ) + (Real.log 4 + 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    simp <;> linarith
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ⟨hlo, hhi⟩ := log_sum_bounds N
  rw [log_sum_via_divisors] at hlo hhi
  have hψ : (∑ d ∈ Icc 1 N, Λ d) ≤ (Real.log 4 + 4) * N := by
    have hc := Chebyshev.psi_le_const_mul_self hN0.le
    rw [Chebyshev.psi, Nat.floor_natCast,
      show Ioc 0 N = Icc 1 N by ext n; simp only [mem_Ioc, mem_Icc]; omega] at hc
    exact hc
  constructor
  · refine le_of_mul_le_mul_left ?_ hN0
    rw [mul_sub, mul_one, mul_sum]
    exact hlo.trans (sum_le_sum fun d hd => (weighted_floor N d (mem_Icc.mp hd).1).1)
  · refine le_of_mul_le_mul_left ?_ hN0
    rw [mul_add, mul_comm (N : ℝ) (Real.log 4 + 4), mul_sum]
    refine le_trans (sum_le_sum (s := Icc 1 N)
      (fun d hd => (weighted_floor N d (mem_Icc.mp hd).1).2)) ?_
    rw [sum_add_distrib]
    exact add_le_add hhi hψ

/-- A missing nonzero term is a prime power p^k with p dividing Q.
Dominate its reciprocal by 2⁻ᵏ, then sum the series for each p. -/
private theorem missing_weight (Q : ℕ) [NeZero Q] (N : ℕ) :
    (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) -
      (∑ d ∈ Icc 1 N, if d.Coprime Q then Λ d / (d : ℝ) else 0) ≤
      ∑ p ∈ Q.primeFactors, Λ p * 2 := by
  let c (p k : ℕ) := Λ p * ((1 : ℝ) / 2) ^ k
  let w (p k d : ℕ) := if p ^ k = d then c p k else 0
  have hc (p k : ℕ) : 0 ≤ c p k := by unfold c; positivity
  have hw (p k d : ℕ) : 0 ≤ w p k d := by
    unfold w
    split
    · exact hc _ _
    · exact le_rfl
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ∑ p ∈ Q.primeFactors, ∑ k ∈ Icc 1 N, w p k d := by
      refine sum_le_sum fun d hd => ?_
      have hnn : 0 ≤ ∑ p ∈ Q.primeFactors, ∑ k ∈ Icc 1 N, w p k d :=
        sum_nonneg fun p _ => sum_nonneg fun k _ => hw p k d
      by_cases hco : d.Coprime Q
      · simpa only [if_pos hco, sub_self] using hnn
      rw [if_neg hco, sub_zero]
      by_cases hz : Λ d = 0
      · simpa only [hz, zero_div] using hnn
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp (vonMangoldt_ne_zero_iff.mp hz)
      have hdvd : p ∣ Q := by
        by_contra h
        exact hco (((hp.coprime_iff_not_dvd).mpr h).pow_left k)
      have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, NeZero.ne Q⟩
      have hkN : k ∈ Icc 1 N := mem_Icc.mpr
        ⟨hk, (Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp hd).2).trans (Nat.log_le_self p N)⟩
      have hinner (p' : ℕ) : 0 ≤ ∑ k' ∈ Icc 1 N, w p' k' (p ^ k) :=
        sum_nonneg fun k' _ => hw p' k' (p ^ k)
      refine le_trans ?_ (single_le_sum (fun p' _ => hinner p') hpQ)
      refine le_trans ?_ (single_le_sum (fun k' _ => hw p k' (p ^ k)) hkN)
      unfold w c
      rw [if_pos rfl, vonMangoldt_apply_pow hk.ne', Nat.cast_pow, div_pow, one_pow,
        ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p) k)
    _ = ∑ p ∈ Q.primeFactors, ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 N, w p k d := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ Q.primeFactors, Λ p * 2 := by
      refine sum_le_sum fun p _ => ?_
      calc
        _ ≤ ∑ k ∈ Icc 1 N, c p k := by
          refine sum_le_sum fun k _ => ?_
          unfold w
          rw [Finset.sum_ite_eq _ (p ^ k) (fun _ => c p k)]
          split
          · exact le_rfl
          · exact hc p k
        _ = Λ p * ∑ k ∈ Icc 1 N, ((1 : ℝ) / 2) ^ k := by
          unfold c
          rw [mul_sum]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
          exact (summable_geometric_two.sum_le_tsum (Icc 1 N)
            (fun _ _ => by positivity)).trans_eq tsum_geometric_two

theorem principal_harmonic_bound (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ, ∀ N : ℕ, |(∑ d ∈ Icc 1 N, if d.Coprime Q then Λ d / (d : ℝ) else 0) -
      Real.log (N : ℝ)| ≤ C := by
  let B : ℝ := ∑ p ∈ Q.primeFactors, Λ p * 2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + B + (Real.log 4 + 4), fun N => ?_⟩
  have he : (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) -
      (∑ d ∈ Icc 1 N, if d.Coprime Q then Λ d / (d : ℝ) else 0) ≤ B :=
    missing_weight Q N
  have hm : (∑ d ∈ Icc 1 N, if d.Coprime Q then Λ d / (d : ℝ) else 0) ≤
      ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    refine sum_le_sum fun d _ => ?_
    split
    · exact le_rfl
    · positivity
  have ⟨hl, hu⟩ := unrestricted_harmonic N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RHRedPrimeRoot
