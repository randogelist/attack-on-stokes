import Zeta7Spine.L1RNG.ConcreteRegistry_uncompiled

/-!
E09. Entirely integer sufficient gate for the exceptional bucket.
All primes assigned none remain charged, with all prime powers.
A uniform or eventual proof of the integer product inequality is needed;
a favorable single scale is not accepted. Prepared source, uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG.ConcreteRegistry.ExceptionalTemplate

def rankProduct {s : Seed} (d : DecodedSeed s) (k : ℕ) : ℕ :=
  ∏ p ∈ d.bucketPrimes k none, p ^ d.bound k p

theorem rankProduct_pos {s : Seed} (d : DecodedSeed s) (k : ℕ) :
    0 < rankProduct d k := by
  unfold rankProduct
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (d.family.prime_of_mem_small k p
    (d.bucket_mem_small k p none hp)).pos _

theorem log_rankProduct {s : Seed} (d : DecodedSeed s) (k : ℕ) :
    Real.log (rankProduct d k : ℝ) =
      ∑ p ∈ d.bucketPrimes k none, (d.bound k p : ℝ) * Real.log (p : ℝ) := by
  have hn : ∀ p ∈ d.bucketPrimes k none,
      ((p : ℝ) ^ d.bound k p) ≠ 0 := by
    intro p hp
    have hpos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (d.family.prime_of_mem_small k p
        (d.bucket_mem_small k p none hp)).pos
    exact pow_ne_zero _ hpos.ne'
  simp only [rankProduct, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod hn]
  simp only [Real.log_pow]

theorem cost_le_log_rankProduct {s : Seed} (d : DecodedSeed s) (k : ℕ)
    (hlocal : ∀ p ∈ d.family.smallPrimes k,
      d.family.cost k p ≤ d.bound k p) :
    d.bucketCost k none ≤ Real.log (rankProduct d k : ℝ) := by
  rw [log_rankProduct d k]
  unfold DecodedSeed.bucketCost
  apply Finset.sum_le_sum
  intro p hp
  have hm := d.bucket_mem_small k p none hp
  have hc : (d.family.cost k p : ℝ) ≤ (d.bound k p : ℝ) := by
    exact_mod_cast hlocal p hm
  exact mul_le_mul_of_nonneg_right hc (d.family.log_prime_nonneg k p hm)

/-- Rational allowance u/v uses log 2 <= 1, a conservative upper bound.
No floating-point log calculation is needed for the integer gate. -/
theorem bound_of_integer_gate {s : Seed} (d : DecodedSeed s) (k u v : ℕ)
    (hv : 0 < v) (hs : (u : ℚ) / (v : ℚ) ≤ s.exceptionalBudget)
    (hlocal : ∀ p ∈ d.family.smallPrimes k,
      d.family.cost k p ≤ d.bound k p)
    (hgate : (rankProduct d k)^v ≤ 2^(u*k^2)) :
    d.bucketCost k none ≤ (s.exceptionalBudget : ℝ) * (k : ℝ)^2 := by
  have hpos : (0 : ℝ) < (rankProduct d k : ℝ) := by
    exact_mod_cast rankProduct_pos d k
  have hgateR : (rankProduct d k : ℝ)^v ≤ (2 : ℝ)^(u*k^2) := by
    exact_mod_cast hgate
  have hlog := Real.log_le_log (pow_pos hpos v) hgateR
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_le_mul_of_nonneg_left hlog2
    (show (0 : ℝ) ≤ (u : ℝ) * (k : ℝ)^2 by positivity)
  have hprod : (v : ℝ) * Real.log (rankProduct d k : ℝ) ≤
      (u : ℝ) * (k : ℝ)^2 := by nlinarith only [hlog, hmul]
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsR : (u : ℝ) / (v : ℝ) ≤ (s.exceptionalBudget : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hs
  calc
    _ ≤ Real.log (rankProduct d k : ℝ) := cost_le_log_rankProduct d k hlocal
    _ ≤ ((u : ℝ) * (k : ℝ)^2) / (v : ℝ) :=
      (le_div_iff₀ hvR).mpr (by simpa only [mul_comm] using hprod)
    _ = ((u : ℝ) / (v : ℝ)) * (k : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsR (sq_nonneg _)

end Zeta7Spine.L1RNG.ConcreteRegistry.ExceptionalTemplate
