import FRONTIER_PRIME.Spine.DivisorMean

/-!
# A divisor majorant for the sixth power of the totient ratio

Bernoulli's inequality controls the Euler factors from 64 onwards.
Expanding the resulting product counts the squarefree divisors once.
-/

set_option autoImplicit false

namespace FrontierPrime

private theorem euler_ratio (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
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
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hprod.ne']
  exact h.symm.trans (mul_comm _ _)

private theorem large_factor {x : ℝ} (hx : 64 ≤ x) :
    (x / (x - 1)) ^ 6 ≤ 1 + (Real.sqrt x)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < (x - 1) / x := div_pos (by linarith) hx0
  have hb : (x - 6) / x ≤ ((x - 1) / x) ^ 6 := by
    calc
      (x - 6) / x = 1 + ((6 : ℕ) : ℝ) * ((x - 1) / x - 1) := by
        norm_num <;> field_simp <;> ring
      _ ≤ _ := one_add_mul_sub_le_pow (by linarith : -1 ≤ (x - 1) / x) 6
  have hs : 8 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 8) hx0.le).mpr (by norm_num <;> exact hx)
  have hs0 : 0 < Real.sqrt x := by linarith
  have haux : 6 * Real.sqrt x + 6 ≤ x := by
    nlinarith [Real.sq_sqrt hx0.le, sq_nonneg (Real.sqrt x - 8)]
  calc
    (x / (x - 1)) ^ 6 = (((x - 1) / x) ^ 6)⁻¹ := by
      rw [← inv_pow, inv_div]
    _ ≤ 1 + (Real.sqrt x)⁻¹ := by
      apply (inv_le_iff_one_le_mul₀' (pow_pos hy 6)).mpr
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
      field_simp <;> linarith

private theorem factor_bound (p : ℕ) (hp : Nat.Prime p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 6 ≤
      (if p < 64 then (64 : ℝ) else 1) * (1 + (Real.sqrt (p : ℝ))⁻¹) := by
  have htwo : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  by_cases h : p < 64
  · rw [if_pos h]
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 :=
      (div_le_iff₀ hpos).mpr (by linarith)
    calc
      _ ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hratio _
      _ = 64 := by norm_num
      _ ≤ _ := le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (by positivity))
  · rw [if_neg h, one_mul]
    exact large_factor (by exact_mod_cast (show 64 ≤ p by omega))

private theorem small_factor_cost (s : Finset ℕ) :
    (∏ p ∈ s, if p < 64 then (64 : ℝ) else 1) ≤ (64 : ℝ) ^ 64 := by
  have hsub : s.filter (fun p => p < 64) ⊆ Finset.range 64 := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  calc
    _ = ∏ _p ∈ s.filter (fun p => p < 64), (64 : ℝ) := by rw [Finset.prod_filter]
    _ = (64 : ℝ) ^ (s.filter (fun p => p < 64)).card := by rw [Finset.prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard

private theorem squarefree_contribution (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ n.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) ≤ divisorPrice n := by
  let f : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  have hback : ∀ t ∈ n.primeFactors.powerset, (f t).primeFactors = t := by
    intro t ht
    apply Nat.primeFactors_prod
    exact fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  have hinj : Set.InjOn f (↑n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hback s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hback t ht))
  have hsub : n.primeFactors.powerset.image f ⊆ n.divisors := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset t n.primeFactors (fun p => p)
      (Finset.mem_powerset.mp ht)) (Nat.prod_primeFactors_dvd n)
  unfold divisorPrice
  rw [Finset.prod_one_add]
  calc
    _ = ∑ d ∈ n.primeFactors.powerset.image f, (Real.sqrt (d : ℝ))⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [f]
      rw [Finset.prod_inv_distrib, Nat.cast_prod,
        Real.sqrt_prod t (x := fun p : ℕ => (p : ℝ)) (by intros; positivity)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

theorem totientPrice_le : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ((n : ℝ) / (n.totient : ℝ)) ^ 6 ≤ K * divisorPrice n := by
  refine ⟨64 ^ 64, by positivity, ?_⟩
  intro n hn
  rw [euler_ratio n hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        ((if p < 64 then (64 : ℝ) else 1) * (1 + (Real.sqrt (p : ℝ))⁻¹)) := by
      refine Finset.prod_le_prod ?_ fun p hp => factor_bound p (Nat.prime_of_mem_primeFactors hp)
      intro p hp
      have hden : 0 < (p : ℝ) - 1 :=
        sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
      exact pow_nonneg (div_nonneg (by positivity) hden.le) _
    _ = (∏ p ∈ n.primeFactors, if p < 64 then (64 : ℝ) else 1) *
        (∏ p ∈ n.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul (small_factor_cost _) (squarefree_contribution n hn)
      (Finset.prod_nonneg (by intros; positivity)) (by positivity)

end FrontierPrime
