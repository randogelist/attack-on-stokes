import UniversalRows

/-! E06 uses only the local Euler root bound and the rational fallback. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment CubicDivisor Finset

private theorem coeff_single_power (a : EulerData) (n p v : ℕ)
    (hp : p ∈ n.divisors) (prime : Nat.Prime p)
    (hv : v ∈ Icc 1 n) (eq : p ^ v = n) :
    a.coeff n = (Real.log (p : ℝ) : ℂ) * ∑ i : Fin a.degree, (a.root p i)^v := by
  unfold EulerData.coeff
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [if_pos prime, Finset.sum_eq_single_of_mem v hv]
    · rw [if_pos eq]
    · intro w _ ne
      apply if_neg
      intro hw
      exact ne (Nat.pow_right_injective prime.two_le (hw.trans eq.symm))
  · intro q hq ne
    apply if_neg
    intro pq
    have hd : q ∣ p ^ v := by rw [eq]; exact Nat.dvd_of_mem_divisors hq
    exact ne ((Nat.prime_dvd_prime_iff_eq pq prime).mp (pq.dvd_of_dvd_pow hd))

private theorem coeff_zero_otherwise (a : EulerData) (n : ℕ)
    (h : ¬ ∃ p ∈ n.divisors, Nat.Prime p ∧ ∃ v ∈ Icc 1 n, p ^ v = n) :
    a.coeff n = 0 := by
  unfold EulerData.coeff
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases prime : Nat.Prime p
  · rw [if_pos prime]
    refine Finset.sum_eq_zero fun v hv => ?_
    exact if_neg (fun he => h ⟨p,hp,prime,v,hv,he⟩)
  · exact if_neg prime

private theorem local_sum_bound (x : Atom) (n p v : ℕ)
    (prime : Nat.Prime p) (eq : p ^ v = n) :
    ‖∑ i : Fin x.data.degree, (x.data.root p i)^v‖ ≤
      (x.data.cost : ℝ) * Real.sqrt (n : ℝ) := by
  have one (i : Fin x.data.degree) :
      ‖(x.data.root p i)^v‖ ≤ Real.sqrt (n : ℝ) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (x.local_bound p prime i) v).trans ?_
    apply Real.le_sqrt_of_sq_le
    apply le_of_eq
    rw [← pow_mul, Nat.mul_comm v 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p),
      ← Nat.cast_pow, eq]
  have hc : x.data.degree ≤ x.data.cost := by unfold EulerData.cost; omega
  calc
    _ ≤ ∑ i : Fin x.data.degree, ‖(x.data.root p i)^v‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin x.data.degree, Real.sqrt (n : ℝ) :=
      Finset.sum_le_sum (fun i _ => one i)
    _ = (x.data.degree : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.sqrt_nonneg _)

theorem atom_coeff_bound (x : Atom) (n : ℕ) (hn : 2 ≤ n) :
    |(x.data.coeff n).re| ≤ (x.data.cost : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnlog := Real.log_nonneg hn1
  by_cases h : ∃ p ∈ n.divisors, Nat.Prime p ∧ ∃ v ∈ Icc 1 n, p ^ v = n
  · obtain ⟨p,hp,prime,v,hv,eq⟩ := h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast prime.one_lt
    have hpn : (p : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_dvd (show 0 < n by omega) (Nat.dvd_of_mem_divisors hp)
    apply (Complex.abs_re_le_norm _).trans
    rw [coeff_single_power x.data n p v hp prime hv eq, norm_mul,
      Complex.norm_of_nonneg (Real.log_nonneg hp1.le), mul_comm]
    exact mul_le_mul (local_sum_bound x n p v prime eq)
      (Real.log_le_log (by linarith only [hp1]) hpn)
      (Real.log_nonneg hp1.le) (by positivity)
  · rw [coeff_zero_otherwise x.data n h, Complex.zero_re, abs_zero]
    positivity

private theorem rational_coeff_bound (k n : ℕ) (hn : 2 ≤ n) :
    |rationalRow.coeff k n| ≤ (rationalRow.cost : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := Real.log_nonneg hn1
  have hc : (1 : ℝ) ≤ (rationalRow.cost : ℝ) := by exact_mod_cast rationalRow.positive
  have h : (1 : ℝ) ≤ (rationalRow.cost : ℝ) * Real.sqrt (n : ℝ) :=
    hc.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hn1))
  change |if k < n ∧ Nat.Prime n then Real.log (n : ℝ) else 0| ≤ _
  split_ifs
  · rw [abs_of_nonneg hl]
    exact le_mul_of_one_le_left hl h
  · rw [abs_zero]
    positivity

theorem pick_coeff_bound (S : Registry) (u k n : ℕ) (hn : 2 ≤ n) :
    |(pick S u).coeff k n| ≤ ((pick S u).cost : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  classical
  by_cases h : ∃ x ∈ S, ∃ t : ℕ, code x.data.row t = u
  · unfold pick
    rw [dif_pos h]
    exact atom_coeff_bound (Classical.choose h) n hn
  · unfold pick
    rw [dif_neg h]
    exact rational_coeff_bound k n hn

end CutConstruction
end
