import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZICore
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Arithmetic

/-!
# Bounds on the OZI Euler product

The cutoff is inclusive. Smooth numbers with prime factors below p + 1
contain every positive n ≤ p. Their reciprocal-power sum is bounded by
the sum over all natural numbers, whose n = 0 term is zero in ℝ.
-/

noncomputable section
namespace BKQ

private def oziDirTerm (k : ℕ) : ℕ →* ℝ where
  toFun n := 1 / (n : ℝ) ^ oddOrder k
  map_one' := by simp
  map_mul' n m := by
    change 1 / ((n * m : ℕ) : ℝ) ^ oddOrder k =
      1 / (n : ℝ) ^ oddOrder k * (1 / (m : ℝ) ^ oddOrder k)
    rw [Nat.cast_mul, mul_pow, div_mul_div_comm, one_mul]

private theorem oziDirTerm_summable (k : ℕ) : Summable (oziDirTerm k) := by
  change Summable (fun n : ℕ => 1 / (n : ℝ) ^ oddOrder k)
  exact Real.summable_one_div_nat_pow.mpr (by unfold oddOrder; omega)

private theorem oziDirTerm_nonneg (k n : ℕ) : 0 ≤ oziDirTerm k n := by
  change 0 ≤ 1 / (n : ℝ) ^ oddOrder k
  exact div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg n) _)

private theorem oziDirTerm_zero (k : ℕ) : oziDirTerm k 0 = 0 := by
  have hg : oddOrder k ≠ 0 := by unfold oddOrder; omega
  change 1 / ((0 : ℕ) : ℝ) ^ oddOrder k = 0
  simp [hg]

private theorem oziDirTerm_total (k : ℕ) : (∑' n : ℕ, oziDirTerm k n) = oddValue k := by
  rw [(oziDirTerm_summable k).tsum_eq_zero_add, oziDirTerm_zero, zero_add]
  have hs := harmonic_split k 1 le_rfl
  rw [Finset.Ico_self, Finset.sum_empty, zero_add] at hs
  exact hs

private theorem oziWindow_eq (p : ℕ) : primeWindow 0 p = Nat.primesBelow (p + 1) :=
  (ozi_all_primes p).trans (Nat.primesBelow_eq_filter_range (p + 1)).symm

/-- The finite product sums precisely over the numbers supported on its primes. -/
theorem oziEuler_eq_smooth (k p : ℕ) :
    oziEuler k p =
      ∑' n : Nat.smoothNumbers (p + 1), 1 / ((n : ℕ) : ℝ) ^ oddOrder k := by
  rw [oziEuler, oziWindow_eq]
  exact EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers
    (f := oziDirTerm k) (oziDirTerm_summable k) (p + 1)

theorem oziEuler_lower (k p : ℕ) :
    (∑ n ∈ Finset.range (p + 1), 1 / (n : ℝ) ^ oddOrder k) ≤ oziEuler k p := by
  rw [oziEuler_eq_smooth]
  let S := Nat.smoothNumbers (p + 1)
  change (∑ n ∈ Finset.range (p + 1), oziDirTerm k n) ≤ ∑' n : S, oziDirTerm k n
  rw [tsum_subtype S (oziDirTerm k)]
  calc
    _ = ∑ n ∈ Finset.range (p + 1), S.indicator (oziDirTerm k) n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h : n ∈ S
      · exact (Set.indicator_of_mem h (oziDirTerm k)).symm
      · have hz : n = 0 := by
          by_contra hne
          exact h (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hne)
            (Finset.mem_range.mp hn))
        rw [Set.indicator_of_notMem h, hz, oziDirTerm_zero]
    _ ≤ _ := ((oziDirTerm_summable k).indicator S).sum_le_tsum _
      (fun n _ => Set.indicator_nonneg (fun m _ => oziDirTerm_nonneg k m) n)

theorem oziEuler_upper (k p : ℕ) : oziEuler k p ≤ oddValue k := by
  rw [oziEuler_eq_smooth, ← oziDirTerm_total k]
  exact Summable.tsum_subtype_le (oziDirTerm k) (Nat.smoothNumbers (p + 1))
    (oziDirTerm_nonneg k) (oziDirTerm_summable k)

end BKQ
end
