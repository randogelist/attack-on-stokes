import LanglandsAssembly.GrandRHPrimeTail

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace GrandRHLaguerreEnvelope

open GrandRHArithmeticSkeleton GrandRHPrimeTail

/-!
# Native finite binomial bound for the frozen prime-Laguerre envelope

The Laguerre generating function is not needed. A single term in
(4+1)^(k+1), followed by the ordinary exponential-series bound, gives
the sharper constant 5/4. The proof uses the actual registered cutoff
and the actual finite Laguerre polynomial, without adding an axiom.
-/

theorem choose_mul_four_pow_le (k j : ℕ) (hj : j ≤ k) :
    (Nat.choose (k + 1) (j + 1) : ℝ) * 4 ^ (j + 1) ≤ 5 ^ (k + 1) := by
  have hm : j + 1 ∈ Finset.range (k + 1 + 1) :=
    Finset.mem_range.mpr (by omega)
  have hs : (5 : ℝ) ^ (k + 1) =
      ∑ l ∈ Finset.range (k + 1 + 1),
        (4 : ℝ) ^ l * (Nat.choose (k + 1) l : ℝ) := by
    simpa only [one_pow, mul_one, show (4 : ℝ) + 1 = 5 by norm_num] using
      add_pow (4 : ℝ) 1 (k + 1)
  have h := Finset.single_le_sum
    (f := fun l : ℕ => (4 : ℝ) ^ l * (Nat.choose (k + 1) l : ℝ))
    (fun l _ => mul_nonneg (pow_nonneg (by norm_num) l) (Nat.cast_nonneg _)) hm
  rw [← hs] at h
  simpa only [mul_comm] using h

theorem choose_le_five_pow_div (k j : ℕ) (hj : j ≤ k) :
    (Nat.choose (k + 1) (j + 1) : ℝ) ≤
      (5 : ℝ) ^ (k + 1) / 4 ^ (j + 1) :=
  (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) _)).mpr
    (choose_mul_four_pow_le k j hj)

/-- Stronger than the envelope obtained from the full generating series. -/
theorem laguerreOne_abs_le_exp (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |laguerreOne k x| ≤ (5 / 4 : ℝ) * 5 ^ k * Real.exp (x / 4) := by
  unfold laguerreOne
  calc
    |∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j /
          (Nat.factorial j : ℝ)| ≤
        ∑ j ∈ Finset.range (k + 1),
          |(-1 : ℝ) ^ j * (Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j /
            (Nat.factorial j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose (k + 1) (j + 1) : ℝ) * x ^ j / (Nat.factorial j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hc : 0 ≤ (Nat.choose (k + 1) (j + 1) : ℝ) := Nat.cast_nonneg _
      have hf : 0 ≤ (Nat.factorial j : ℝ) := Nat.cast_nonneg _
      simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg hc, abs_of_nonneg hx, abs_of_nonneg hf]
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (5 / 4 : ℝ) * 5 ^ k * ((x / 4) ^ j / (Nat.factorial j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := by
        have hh := Finset.mem_range.mp hj
        omega
      calc
        _ ≤ ((5 : ℝ) ^ (k + 1) / 4 ^ (j + 1)) * x ^ j / (Nat.factorial j : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (choose_le_five_pow_div k j hj')
              (pow_nonneg hx j)) (Nat.cast_nonneg _)
        _ = _ := by
          rw [pow_succ (5 : ℝ) k, pow_succ (4 : ℝ) j, div_pow]
          have hf : (Nat.factorial j : ℝ) ≠ 0 := by positivity
          have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [hf, h4] <;> ring
    _ = (5 / 4 : ℝ) * 5 ^ k *
        (∑ j ∈ Finset.range (k + 1), (x / 4) ^ j / (Nat.factorial j : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (div_nonneg hx (by norm_num)) (k + 1)) (by positivity)

/-- The fixed rational decay rate is justified by a finite lower bound
for exp(2), rather than a numerical oracle or approximate computation. -/
theorem five_div_exp_two_le : (5 : ℝ) / Real.exp 2 ≤ 677 / 1000 := by
  have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 10
  have h' : (5000 / 677 : ℝ) ≤ Real.exp 2 := by
    norm_num [Finset.sum_range_succ] at h
    linarith
  apply (div_le_iff₀ (Real.exp_pos 2)).mpr
  linarith

theorem cutoff_log_lower (k n : ℕ) (hn : 2 ≤ n)
    (hout : n ∉ Finset.Icc 2 (primeCutoff k)) :
    4 * (k : ℝ) ≤ Real.log (n : ℝ) := by
  have hf : primeCutoff k < n := by
    by_contra! h
    exact hout (Finset.mem_Icc.mpr ⟨hn, h⟩)
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : Real.exp (4 * (k : ℝ)) < (n : ℝ) :=
    Nat.lt_of_floor_lt (show Nat.floor (Real.exp (4 * (k : ℝ))) < n from hf)
  exact (Real.le_log_iff_exp_le hN).mpr he.le

theorem laguerreTailEnvelope_native (A : AutomorphicData) :
    LaguerreTailEnvelope A := by
  intro D k n hout
  by_cases hn : 2 ≤ n
  · have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n by omega))
    have hL := laguerreOne_abs_le_exp k (5 * Real.log (n : ℝ)) (by positivity)
    have he : Real.exp (5 * Real.log (n : ℝ) / 4) =
        Real.rpow (n : ℝ) (5 / 4 : ℝ) := by
      change Real.exp (5 * Real.log (n : ℝ) / 4) = (n : ℝ) ^ (5 / 4 : ℝ)
      rw [Real.rpow_def_of_pos hN]
      congr 1
      ring
    rw [he] at hL
    have hdecay : Real.rpow (n : ℝ) (-1 / 2 : ℝ) ≤
        Real.exp (-(2 : ℝ) * (k : ℝ)) := by
      change (n : ℝ) ^ (-1 / 2 : ℝ) ≤ Real.exp (-(2 : ℝ) * (k : ℝ))
      rw [Real.rpow_def_of_pos hN]
      apply Real.exp_le_exp.mpr
      linarith [cutoff_log_lower k n hn hout]
    have hratio :
        Real.rpow (n : ℝ) (5 / 4 : ℝ) / (n : ℝ) ^ (3 : ℕ) =
          Real.rpow (n : ℝ) (-1 / 2 : ℝ) / Real.rpow (n : ℝ) (5 / 4 : ℝ) := by
      calc
        _ = Real.rpow (n : ℝ) ((5 / 4 : ℝ) - (3 : ℝ)) := by
          change (n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ) ^ (3 : ℕ) =
            (n : ℝ) ^ ((5 / 4 : ℝ) - (3 : ℝ))
          rw [Real.rpow_sub hN]
          have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
            exact Real.rpow_natCast (n : ℝ) 3
          rw [h3]
        _ = Real.rpow (n : ℝ) ((-1 / 2 : ℝ) - (5 / 4 : ℝ)) := by
          congr 1
          norm_num
        _ = _ := Real.rpow_sub hN _ _
    have hnorm : ‖primeLaguerreTerm A D k n‖ =
        ‖A.vonMangoldt D n‖ / (n : ℝ) ^ (3 : ℕ) *
          |laguerreOne k (5 * Real.log (n : ℝ))| := by
      unfold primeLaguerreTerm
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
    have hw : 0 ≤ absolutePrimeWeight A D n := absolutePrimeWeight_nonneg A D n
    have hpow : ((5 : ℝ) / Real.exp 2) ^ k ≤ (677 / 1000 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) five_div_exp_two_le k
    calc
      ‖fullPrimeTerm A D k n‖ =
          ‖A.vonMangoldt D n‖ / (n : ℝ) ^ (3 : ℕ) *
            |laguerreOne k (5 * Real.log (n : ℝ))| := by
        rw [fullPrimeTerm, if_pos hn, hnorm]
      _ ≤ ‖A.vonMangoldt D n‖ / (n : ℝ) ^ (3 : ℕ) *
          ((5 / 4 : ℝ) * 5 ^ k * Real.rpow (n : ℝ) (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (5 / 4 : ℝ) * 5 ^ k * absolutePrimeWeight A D n *
          Real.rpow (n : ℝ) (-1 / 2 : ℝ) := by
        rw [absolutePrimeWeight, if_pos hn]
        calc
          _ = (5 / 4 : ℝ) * 5 ^ k * ‖A.vonMangoldt D n‖ *
              (Real.rpow (n : ℝ) (5 / 4 : ℝ) / (n : ℝ) ^ (3 : ℕ)) := by ring
          _ = _ := by rw [hratio]; ring
      _ ≤ (5 / 4 : ℝ) * 5 ^ k * absolutePrimeWeight A D n *
          Real.exp (-(2 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = (5 / 4 : ℝ) * ((5 : ℝ) / Real.exp 2) ^ k * absolutePrimeWeight A D n := by
        rw [mul_comm (-(2 : ℝ)) (k : ℝ), Real.exp_nat_mul, Real.exp_neg, div_pow]
        ring
      _ ≤ (5 / 4 : ℝ) * (677 / 1000 : ℝ) ^ k * absolutePrimeWeight A D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hw
      _ ≤ (25 / 16 : ℝ) * (677 / 1000 : ℝ) ^ k * absolutePrimeWeight A D n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) k)) hw
      _ = _ := by ring
  · simp [fullPrimeTerm, absolutePrimeWeight, hn]

/-- The frozen exponential tail now needs just the exact Euler/Taylor
coefficient identity and the ordinary absolute prime moment. -/
theorem exponentialTail_of_primeIdentity_and_absoluteMoment
    (A : AutomorphicData) (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A) :
    ExponentialTail A :=
  exponentialTail_of_primeMoment A I P (laguerreTailEnvelope_native A)

end GrandRHLaguerreEnvelope
end LanglandsAssembly
