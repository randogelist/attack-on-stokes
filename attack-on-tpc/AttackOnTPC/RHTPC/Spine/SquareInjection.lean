import AttackOnTPC.RHTPC.Spine.DiscreteMargin

/-!
# A finite lower bound from squares

The square of each prime power has the same von Mangoldt weight. Restrict
the proper prime powers to those squares, retaining the zero-weight endpoint
at n+1 so that the comparison also holds when m² = n+1.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

open ArithmeticFunction

def integratedPsi (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, ((k : ℝ) - (j : ℝ)) * ArithmeticFunction.vonMangoldt j

private def correction (k j : ℕ) : ℝ :=
  ((k : ℝ) - (j : ℝ)) *
    (vonMangoldt j - Real.log j * (if j.Prime then (1 : ℝ) else 0))

private theorem square_sum_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n+1), f j) = (∑ j ∈ Finset.Icc 2 n, f j) + f (n+1) := by
  have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem base_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ))) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : (∑ j ∈ Finset.Icc 2 n, (((n+1 : ℕ) : ℝ) + 1 - (j : ℝ))) =
        (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ))) +
          ∑ _j ∈ Finset.Icc 2 n, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [square_sum_step _ hn, he, ih, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.cast_sub (show 2 ≤ n+1 by omega)]
    push_cast
    ring

private theorem correction_split {n : ℕ} (hn : 2 ≤ n) :
    discreteSignal n = (n : ℝ) * ((n : ℝ)-1) / 2 - integratedPsi (n+1) +
      ∑ j ∈ Finset.Icc 2 (n+1), correction (n+1) j := by
  have hsum : (∑ j ∈ Finset.Icc 2 (n+1),
      (((n+1 : ℕ) : ℝ) - (j : ℝ)) * primeLogDefect j) = discreteSignal n := by
    rw [square_sum_step _ hn, sub_self, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
      discreteSignal]
  have hbase : (∑ j ∈ Finset.Icc 2 (n+1), (((n+1 : ℕ) : ℝ) - (j : ℝ))) =
      (n : ℝ) * ((n : ℝ)-1) / 2 := by
    rw [square_sum_step _ hn, sub_self, add_zero, Nat.cast_add, Nat.cast_one, base_sum hn]
  rw [← hsum, ← hbase, integratedPsi, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold primeLogDefect correction
  ring

private theorem correction_nonneg {k j : ℕ} (hj : j ≤ k) : 0 ≤ correction k j := by
  unfold correction
  refine mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) ?_
  by_cases hp : j.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · rw [if_neg hp, mul_zero, sub_zero]
    exact vonMangoldt_nonneg

private theorem square_not_prime {j : ℕ} (hj : 2 ≤ j) : ¬ (j^2).Prime := by
  intro hp
  have hd : j ∣ j^2 := ⟨j, sq j⟩
  rcases (Nat.dvd_prime hp).mp hd with hh | hh
  · omega
  · nlinarith

private theorem square_correction (k m : ℕ) (hm : m^2 ≤ k) :
    (m : ℝ) * integratedPsi m ≤ ∑ j ∈ Finset.Icc 2 k, correction k j := by
  have hsub : (Finset.Icc 2 m).image (fun j => j^2) ⊆ Finset.Icc 2 k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.pow_le_pow_left hu 2).trans hm⟩
  have hinj : Set.InjOn (fun j : ℕ => j^2) (Finset.Icc 2 m : Set ℕ) := by
    intro i _ j _ he
    change i^2 = j^2 at he
    rcases lt_trichotomy i j with hij | hij | hij
    · have hle : (i+1)^2 ≤ j^2 := Nat.pow_le_pow_left hij 2
      nlinarith
    · exact hij
    · have hle : (j+1)^2 ≤ i^2 := Nat.pow_le_pow_left hij 2
      nlinarith
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 m, correction k (j^2) := by
      rw [integratedPsi, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
      have hu' : (j : ℝ) ≤ m := Nat.cast_le.mpr hu
      have hm' : (m : ℝ)^2 ≤ k := by exact_mod_cast hm
      have hw : (m : ℝ) * ((m : ℝ) - j) ≤ (k : ℝ) - ((j^2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        nlinarith only [hm', mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) j)]
      rw [correction, if_neg (square_not_prime hl), mul_zero, sub_zero,
        vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw vonMangoldt_nonneg
    _ = ∑ i ∈ (Finset.Icc 2 m).image (fun j => j^2), correction k i := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ hi _ => correction_nonneg (Finset.mem_Icc.mp hi).2)

theorem discreteSignal_lower (n m : ℕ) (hn : 2 ≤ n) (hm : m^2 ≤ n+1) :
    (n : ℝ) * ((n : ℝ)-1) / 2 - integratedPsi (n+1) + (m : ℝ) * integratedPsi m ≤
      discreteSignal n := by
  rw [correction_split hn]
  exact add_le_add le_rfl (square_correction (n+1) m hm)

end AttackOnTPC.RHTPC
