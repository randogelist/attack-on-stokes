import FRONTIER_PRIME.DegreeFactorization
import FRONTIER_PRIME.UniformChebotarev.Defs

/-! The primes below either exponent or the square root of the height
can all be charged to the square-root error. The only prime for which
p exceeds (p - 1)² is 2. -/

set_option autoImplicit false

namespace FrontierPrime.UC

private theorem product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p) ≤ 2 * (∏ p ∈ s, (p - 1)) ^ 2 := by
  have hodd : (∏ p ∈ s.erase 2, p) ≤ (∏ p ∈ s, (p - 1)) ^ 2 := by
    rw [← Finset.prod_erase s (f := fun p => p - 1) (a := 2) rfl, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun p _ => Nat.zero_le p) ?_
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have htwo := (hs p hmem).two_le
    rw [pow_two]
    exact (show p ≤ 2 * (p - 1) by omega).trans
      (Nat.mul_le_mul_right (p - 1) (by omega))
  by_cases h : 2 ∈ s
  · rw [← Finset.mul_prod_erase s (fun p => p) h]
    exact Nat.mul_le_mul_left 2 hodd
  · rw [Finset.erase_eq_of_notMem h] at hodd
    exact hodd.trans (le_mul_of_one_le_left (Nat.zero_le _) (by decide : 1 ≤ 2))

private theorem totient_square (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  let R := ∏ p ∈ n.primeFactors, p
  let P := ∏ p ∈ n.primeFactors, (p - 1)
  let c := n / R
  have hr : R ≤ 2 * P ^ 2 :=
    product_bound n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hc : c ≤ c ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self c
  have hφ : n.totient = c * P := Nat.totient_eq_div_primeFactors_mul n
  calc
    n = c * R := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm
    _ ≤ c ^ 2 * (2 * P ^ 2) := Nat.mul_le_mul hc hr
    _ = 2 * n.totient ^ 2 := by rw [hφ]; ring

private theorem degree_size {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m) :
    max m n ≤ (2 * ES.degreeK m n) ^ 2 := by
  have hm0 : 0 < m := by omega
  have hdeg := (FRONTIER_PRIME_JOINT_DEGREE hm0 hn hc).1
  have hφ : (m * n).totient ≤ ES.degreeK m n := by
    have h := (Nat.mul_le_mul_right (m * n).totient hm).trans hdeg
    omega
  calc
    max m n ≤ m * n := max_le
      (by simpa only [mul_one] using Nat.mul_le_mul_left m hn)
      (by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ m from hm0))
    _ ≤ 2 * (m * n).totient ^ 2 := totient_square _
    _ ≤ 2 ^ 2 * ES.degreeK m n ^ 2 :=
      Nat.mul_le_mul (by decide : 2 ≤ 2 ^ 2) (pow_le_pow_left₀ (Nat.zero_le _) hφ 2)
    _ = _ := (mul_pow _ _ _).symm

theorem cutoff_le {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m)
    (hv : 2 ≤ v) :
    ((min v (max (max m n) (Nat.sqrt v)) : ℕ) : ℝ) ≤
      2 * (ES.degreeK m n : ℝ) * Real.sqrt (v : ℝ) := by
  have hmn := degree_size hm hn hc
  have hcut : (min v (max (max m n) (Nat.sqrt v))) ^ 2 ≤
      (2 * ES.degreeK m n) ^ 2 * v := by
    rcases le_total (Nat.sqrt v) (max m n) with h | h
    · rw [max_eq_left h, pow_two (min v (max m n))]
      exact Nat.mul_le_mul ((min_le_right _ _).trans hmn) (min_le_left _ _)
    · rw [max_eq_right h]
      have h1 : 1 ≤ (2 * ES.degreeK m n) ^ 2 :=
        le_trans (by omega : 1 ≤ m) ((le_max_left _ _).trans hmn)
      calc
        _ ≤ (Nat.sqrt v) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) (min_le_right _ _) 2
        _ ≤ v := Nat.sqrt_le' v
        _ ≤ _ := by simpa only [one_mul] using Nat.mul_le_mul_right v h1
  have hv0 : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hsq : ((min v (max (max m n) (Nat.sqrt v)) : ℕ) : ℝ) ^ 2 ≤
      (2 * (ES.degreeK m n : ℝ) * Real.sqrt (v : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv0.le]
    exact_mod_cast hcut
  have h := Real.sqrt_le_sqrt hsq
  have hr : 0 ≤ 2 * (ES.degreeK m n : ℝ) * Real.sqrt (v : ℝ) := by positivity
  rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq hr] at h

end FrontierPrime.UC
