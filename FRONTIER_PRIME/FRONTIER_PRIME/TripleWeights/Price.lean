import FRONTIER_PRIME.Spine.ThreeForms

/-!
# Cost of the primes dividing the exceptional product

The Euler product counts a common prime only once. Separating the
four factors costs at most the product of their totient ratios.
The two consecutive arguments in the weight U absorb b and b + 1.
-/

set_option autoImplicit false

noncomputable section
namespace FrontierPrime.TW

private def totRatio (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ)

private theorem totRatio_nonneg (n : ℕ) : 0 ≤ totRatio n := by
  unfold totRatio
  positivity

private theorem totRatio_prod (n : ℕ) (hn : 0 < n) :
    totRatio n = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hφ : 0 < (n.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hn)
  have hprod : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => sub_pos.mpr ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hcast : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp), Nat.cast_one]
  have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  rw [hcast] at h
  unfold totRatio
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hprod.ne']
  exact h.symm.trans (mul_comm _ _)

private theorem local_product_ge_one (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
  calc
    (1 : ℝ) = ∏ _p ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod (by intros; norm_num) ?_
      intro p hp
      have h : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
      exact (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)

private theorem totRatio_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    totRatio (m * n) ≤ totRatio m * totRatio n := by
  have hmn := Nat.mul_pos hm hn
  have hu : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm.ne' hn.ne'
  have hi := local_product_ge_one (m.primeFactors ∩ n.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)
  calc
    totRatio (m * n) ≤ totRatio (m * n) *
        (∏ p ∈ m.primeFactors ∩ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) :=
      le_mul_of_one_le_right (totRatio_nonneg _) hi
    _ = _ := by
      rw [totRatio_prod _ hmn, hu, Finset.prod_union_inter, totRatio_prod _ hm,
        totRatio_prod _ hn]

private theorem first_cube {a : ℕ} (ha : 0 < a) : totRatio a ^ 3 ≤ U a := by
  have h : 1 ≤ totRatio a := by
    rw [totRatio_prod a ha]
    exact local_product_ge_one _ fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    _ ≤ totRatio a ^ 6 := pow_le_pow_right₀ h (by decide : 3 ≤ 6)
    _ = W a := rfl
    _ ≤ U a := le_add_of_nonneg_right (W_nonneg (a + 1))

private theorem adjacent_cubes (b : ℕ) :
    totRatio b ^ 3 * totRatio (b + 1) ^ 3 ≤ U b := by
  change totRatio b ^ 3 * totRatio (b + 1) ^ 3 ≤ totRatio b ^ 6 + totRatio (b + 1) ^ 6
  nlinarith only [sq_nonneg (totRatio b ^ 3 - totRatio (b + 1) ^ 3),
    sq_nonneg (totRatio b ^ 3), sq_nonneg (totRatio (b + 1) ^ 3)]

theorem bad_price (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (((6 * a * b * (b + 1) : ℕ) : ℝ) / ((6 * a * b * (b + 1) : ℕ).totient : ℝ)) ^ 3 ≤
      27 * U a * U b := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hsix : 0 < (6 : ℕ) := by decide
  have hsa := Nat.mul_pos hsix ha'
  have hsab := Nat.mul_pos hsa hb'
  have h₆ : totRatio 6 = 3 := by
    unfold totRatio
    have hφ : Nat.totient 6 = 2 := by
      change Nat.totient (2 * 3) = 2
      rw [Nat.totient_mul (by decide : Nat.Coprime 2 3), Nat.totient_two,
        Nat.totient_prime (by decide : Nat.Prime 3)]
    rw [hφ]
    norm_num
  have h : totRatio (6 * a * b * (b + 1)) ≤
      3 * totRatio a * totRatio b * totRatio (b + 1) := by
    calc
      _ ≤ totRatio (6 * a * b) * totRatio (b + 1) :=
        totRatio_mul hsab (Nat.succ_pos b)
      _ ≤ totRatio (6 * a) * totRatio b * totRatio (b + 1) :=
        mul_le_mul_of_nonneg_right (totRatio_mul hsa hb') (totRatio_nonneg (b + 1))
      _ ≤ totRatio 6 * totRatio a * totRatio b * totRatio (b + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (totRatio_mul hsix ha') (totRatio_nonneg b))
          (totRatio_nonneg (b + 1))
      _ = _ := by rw [h₆]
  calc
    _ ≤ (3 * totRatio a * totRatio b * totRatio (b + 1)) ^ 3 :=
      pow_le_pow_left₀ (totRatio_nonneg _) h 3
    _ = 27 * totRatio a ^ 3 * (totRatio b ^ 3 * totRatio (b + 1) ^ 3) := by ring
    _ ≤ 27 * U a * U b :=
      mul_le_mul (mul_le_mul_of_nonneg_left (first_cube ha') (by norm_num)) (adjacent_cubes b)
        (mul_nonneg (pow_nonneg (totRatio_nonneg _) _) (pow_nonneg (totRatio_nonneg _) _))
        (mul_nonneg (by norm_num) (U_nonneg a))

end FrontierPrime.TW
end
