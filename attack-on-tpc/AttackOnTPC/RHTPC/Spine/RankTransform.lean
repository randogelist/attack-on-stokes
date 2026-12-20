import AttackOnTPC.RHTPC.Spine.Definitions
import AttackOnTPC.RHTPC.Spine.Predictor

/-!
# A finite comparison between the two cumulative discrepancies

Count the pairs (i,m) for which the threshold of rank i has been reached
by time m. Summing by rank gives a partial sum maximized at the current
count. Using each of the two counts in turn bounds U from both sides.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def U (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, ((⌊C m⌋₊ : ℝ) - (primeCount m : ℝ))

theorem lt_primeCount_iff (i n : ℕ) :
    i < primeCount n ↔ Nat.nth Nat.Prime i ≤ n := by
  have he : primeCount n = Nat.count Nat.Prime (n+1) := by
    rw [primeCount, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le h.1.2, h.2⟩,
      fun h => ⟨⟨h.2.two_le, Nat.le_of_lt_succ h.1⟩, h.2⟩⟩
  rw [he, Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, Nat.lt_succ_iff]

theorem lt_floor_C_iff (i n : ℕ) :
    i < ⌊C n⌋₊ ↔ a (i+1) ≤ n := by
  constructor
  · intro hi
    have hn : 2 ≤ n := by
      by_contra! hlt
      simp [C, Finset.Icc_eq_empty_of_lt hlt] at hi
    have hc : 0 ≤ C n := by
      unfold C
      exact Finset.sum_nonneg fun m _ => inv_nonneg.mpr (h_nonneg m)
    exact a_min hn ((Nat.cast_le.mpr (Nat.succ_le_of_lt hi)).trans (Nat.floor_le hc))
  · intro ha
    exact Nat.lt_of_succ_le (Nat.le_floor ((a_spec (i+1)).2.trans (C_mono ha)))

private def area (b : ℕ → ℕ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ((n : ℝ) + 1 - (b i : ℝ))

private theorem sum_count_eq_area (r b : ℕ → ℕ)
    (hb : ∀ i, 2 ≤ b i) (hinv : ∀ i m, i < r m ↔ b i ≤ m) (n : ℕ) :
    (∑ m ∈ Finset.Icc 2 n, (r m : ℝ)) = area b n (r n) := by
  calc
    _ = ∑ m ∈ Finset.Icc 2 n, ∑ i ∈ Finset.range (r n),
          (if b i ≤ m then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hset : (Finset.range (r n)).filter (fun i => b i ≤ m) = Finset.range (r m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => (hinv i m).2 h.2, fun h =>
          ⟨(hinv i n).2 (((hinv i m).1 h).trans (Finset.mem_Icc.mp hm).2), (hinv i m).1 h⟩⟩
      rw [← Finset.sum_filter, hset]
      simp
    _ = area b n (r n) := by
      rw [Finset.sum_comm, area]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hset : (Finset.Icc 2 n).filter (fun m => b i ≤ m) = Finset.Icc (b i) n := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hb i).trans h.1, h.2⟩, h.1⟩⟩
      have hbi : b i ≤ n := (hinv i n).1 (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
        Nat.cast_sub (hbi.trans (Nat.le_succ n)), Nat.cast_add, Nat.cast_one]

private theorem area_max (b : ℕ → ℕ) (n r k : ℕ) (hinv : ∀ i, i < r ↔ b i ≤ n) :
    area b n k ≤ area b n r := by
  let f (i : ℕ) : ℝ := (n : ℝ) + 1 - (b i : ℝ)
  change (∑ i ∈ Finset.range k, f i) ≤ ∑ i ∈ Finset.range r, f i
  rcases le_total k r with hkr | hrk
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkr) ?_
    intro i hi _
    have hbi : b i ≤ n := (hinv i).1 (Finset.mem_range.mp hi)
    exact sub_nonneg.mpr ((Nat.cast_le.mpr hbi).trans (le_add_of_nonneg_right zero_le_one))
  · have hneg : (∑ i ∈ Finset.range r, -f i) ≤ ∑ i ∈ Finset.range k, -f i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrk) ?_
      intro i _ hi
      have hbi : n < b i := lt_of_not_ge fun h => hi (Finset.mem_range.mpr ((hinv i).2 h))
      apply neg_nonneg.mpr
      apply sub_nonpos.mpr
      exact_mod_cast (Nat.succ_le_of_lt hbi)
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hneg

private theorem U_eq_area (n : ℕ) :
    U n = area (fun i => a (i+1)) n ⌊C n⌋₊ - area (Nat.nth Nat.Prime) n (primeCount n) := by
  rw [U, Finset.sum_sub_distrib,
    sum_count_eq_area (fun m => ⌊C m⌋₊) (fun i => a (i+1))
      (fun i => (a_spec (i+1)).1) lt_floor_C_iff n,
    sum_count_eq_area primeCount (Nat.nth Nat.Prime)
      (fun i => (Nat.prime_nth_prime i).two_le) lt_primeCount_iff n]

private theorem D_eq_area (n k : ℕ) :
    D k = area (fun i => a (i+1)) n k - area (Nat.nth Nat.Prime) n k := by
  unfold area D
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem D_le_U (n : ℕ) : D (primeCount n) ≤ U n := by
  rw [D_eq_area n (primeCount n), U_eq_area]
  exact sub_le_sub (area_max (fun i => a (i+1)) n ⌊C n⌋₊ (primeCount n)
    (fun i => lt_floor_C_iff i n)) le_rfl

theorem U_le_D (n : ℕ) : U n ≤ D ⌊C n⌋₊ := by
  rw [D_eq_area n ⌊C n⌋₊, U_eq_area]
  exact sub_le_sub le_rfl (area_max (Nat.nth Nat.Prime) n (primeCount n) ⌊C n⌋₊
    (fun i => lt_primeCount_iff i n))

end AttackOnTPC.RHTPC
