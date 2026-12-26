import HLChan.Spine.ChanEndpoints

/-!
Squarefree divisor and root counts for Chan's finite sieve.
The estimates are uniform in the integer being factored.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

/-- Only boundedly many primes can fail the comparison K ≤ p^a. -/
private theorem prime_product_bound (K P : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ p : ℕ, P ≤ p → (K : ℝ) ≤ (p : ℝ) ^ a) (n : ℕ) (hn : n ≠ 0) :
    (K : ℝ) ^ n.primeFactors.card ≤ ((K : ℝ) + 1) ^ P * (n : ℝ) ^ a := by
  let S := n.primeFactors
  let b := fun p : ℕ => if p < P then (K : ℝ) + 1 else 1
  have hb : (∏ p ∈ S, b p) ≤ ((K : ℝ) + 1) ^ P := by
    have hc : (S.filter (fun p => p < P)).card ≤ P := by
      have hsub : S.filter (fun p => p < P) ⊆ Finset.range P :=
        fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    dsimp [b]
    rw [← Finset.prod_filter (s := S) (fun p => p < P) (fun _ => (K : ℝ) + 1), Finset.prod_const]
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg K)) hc
  have hp : (∏ p ∈ S, (p : ℝ) ^ a) ≤ (n : ℝ) ^ a := by
    rw [Real.finsetProd_rpow S (fun p => (p : ℝ)) (by intros; positivity)]
    refine Real.rpow_le_rpow (Finset.prod_nonneg (by intros; positivity)) ?_ ha.le
    have hprod : (∏ p ∈ S, p) ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
    calc
      (∏ p ∈ S, (p : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) :=
        (Nat.cast_prod (R := ℝ) (fun p : ℕ => p) S).symm
      _ ≤ (n : ℝ) := Nat.cast_le.mpr hprod
  calc
    _ = ∏ _p ∈ S, (K : ℝ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, b p * (p : ℝ) ^ a := by
      refine Finset.prod_le_prod (by intros; positivity) ?_
      intro p h
      by_cases hlt : p < P
      · have hone : (1 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le
        simp only [b, if_pos hlt]
        exact le_trans (by linarith : (K : ℝ) ≤ (K : ℝ) + 1)
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hone ha.le))
      · simpa only [b, if_neg hlt, one_mul] using hP p (le_of_not_gt hlt)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul hb hp (Finset.prod_nonneg (by intros; positivity)) (by positivity)

/-- The subpower estimate with both the base and the degree fixed. -/
theorem omega_subpower (K j : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, n ≠ 0 → n ≤ (2 * x) ^ j →
      (K : ℝ) ^ n.primeFactors.card ≤ (x : ℝ) ^ δ := by
  let m := 2 * j + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  let a := (δ / 2) / (m : ℝ)
  have ha : 0 < a := div_pos (by positivity) hm
  have hg (d : ℝ) (h : 0 < d) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  obtain ⟨P, hP⟩ := eventually_atTop.1 ((hg a ha).eventually (eventually_ge_atTop (K : ℝ)))
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      (hg (δ / 2) (by positivity)).eventually (eventually_ge_atTop (((K : ℝ) + 1) ^ P))]
    with x hx hC
  intro n hn hnx
  have hx0 : 0 < x := by omega
  have hxR : 0 < (x : ℝ) := by positivity
  have hnm : n ≤ x ^ m := calc
    n ≤ (2 * x) ^ j := hnx
    _ ≤ (x ^ 2) ^ j := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right x hx) _
    _ = x ^ (2 * j) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hx0 (Nat.le_succ _)
  have hna : (n : ℝ) ^ a ≤ (x : ℝ) ^ (δ / 2) := calc
    _ ≤ ((x : ℝ) ^ m) ^ a := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm) ha.le
    _ = _ := by
      rw [← Real.rpow_natCast_mul hxR.le, show (m : ℝ) * a = δ / 2 from
        mul_div_cancel₀ _ hm.ne']
  refine (prime_product_bound K P a ha hP n hn).trans ?_
  refine (mul_le_mul hC hna (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hxR, add_halves]

private theorem eq_of_same_prime_residues {a b q : ℕ} (hsq : Squarefree q)
    (ha : a < q) (hb : b < q) (hab : ∀ p ∈ q.primeFactors, a ≡ b [MOD p]) :
    a = b := by
  have hle (i j : ℕ) (hi : i < q) (hj : j < q) (hij : i ≤ j)
      (h : ∀ p ∈ q.primeFactors, i ≡ j [MOD p]) : i = j := by
    by_cases hz : j - i = 0
    · omega
    have hd : q ∣ j - i := by
      have hsub : q.primeFactors ⊆ (j - i).primeFactors := by
        intro p hp
        exact (Nat.mem_primeFactors_of_ne_zero hz).mpr
          ⟨Nat.prime_of_mem_primeFactors hp, (Nat.modEq_iff_dvd' hij).mp (h p hp)⟩
      simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
        (Nat.prod_primeFactors_dvd_iff hz).mpr hsub
    exact ((Nat.modEq_iff_dvd' hij).mpr hd).eq_of_lt_of_lt hi hj
  rcases le_total a b with h | h
  · exact hle a b ha hb h hab
  · exact (hle b a hb ha h (fun p hp => (hab p hp).symm)).symm

/-- Assign each prime a shift killed at this root. The assignment determines
the root, even if several shifts are killed by the same prime. -/
theorem root_count_le (s : Finset ℕ) {q : ℕ} (hsq : Squarefree q) :
    rootCount s q ≤ s.card ^ q.primeFactors.card := by
  let A := (Finset.range q).filter (fun a => q ∣ tupleProduct s a)
  have hit : ∀ a : ↥A, ∀ p : ↥(q.primeFactors), ∃ h : ↥s, p.val ∣ a.val + 1 + h.val := by
    intro a p
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hd : p.val ∣ tupleProduct s a.val :=
      dvd_trans (Nat.dvd_of_mem_primeFactors p.property) (Finset.mem_filter.mp a.property).2
    unfold tupleProduct at hd
    obtain ⟨h, hh, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (S := s)
      (fun h => a.val + 1 + h)).mp hd
    exact ⟨⟨h, hh⟩, hdiv⟩
  choose f hf using hit
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply eq_of_same_prime_residues hsq
      (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp b.property).1)
    intro p hp
    let r : ↥(q.primeFactors) := ⟨p, hp⟩
    have h₁ := hf a r
    rw [he] at h₁
    exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_right_cancel' (f b r).val
      (h₁.modEq_zero_nat.trans (hf b r).zero_modEq_nat))
  simpa only [Fintype.card_fun, Fintype.card_coe, rootCount, A] using
    Fintype.card_le_of_injective f hinj

/-- The nonzero summands inject into the subsets of the prime support. -/
private theorem mobius_sum_le (A : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hd : ∀ r ∈ A, r ∣ N) : |∑ r ∈ A, muR r| ≤ (2 : ℝ) ^ N.primeFactors.card := by
  let T := A.filter (fun r => Squarefree r)
  have he : (∑ r ∈ T, muR r) = ∑ r ∈ A, muR r := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro r hr hn
    have hns : ¬ Squarefree r := fun hs => hn (Finset.mem_filter.mpr ⟨hr, hs⟩)
    simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  have hc : T.card ≤ 2 ^ N.primeFactors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro r hr
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (hd r (Finset.mem_filter.mp hr).1) hN)
    · intro r hr t ht h
      exact (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hr).2).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h).trans
          (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ht).2))
  rw [← he]
  calc
    _ ≤ ∑ r ∈ T, |muR r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _r ∈ T, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      simp [muR, ArithmeticFunction.moebius_apply_of_squarefree
        (show Squarefree r from (Finset.mem_filter.mp hr).2), abs_pow]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

theorem divisor_sums_le (z N : ℕ) (hn : N ≠ 0) :
    |truncated z N| ≤ (2 : ℝ) ^ N.primeFactors.card ∧
    |crossing z N| ≤ (2 : ℝ) ^ N.primeFactors.card := by
  constructor
  · exact mobius_sum_le _ hn fun _ hr => (Finset.mem_filter.mp hr).2
  · simp only [crossing]
    split
    · exact mobius_sum_le _ hn fun _ hr => (Finset.mem_filter.mp hr).2.1
    · rw [abs_zero]
      positivity

end MasterPackage.HardyLittlewood.ChanEndpoints
