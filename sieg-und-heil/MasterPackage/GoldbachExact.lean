import MasterPackage.ArithmeticSpecialisations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.GoldbachExact

open GoldbachConjecture
open ArithmeticSpecialisations

/-!
# Exact Goldbach weighted-count sector

The existing project already proves positive logarithmic weighted count implies
an actual prime pair.  The reverse implication is elementary because every
valid prime-pair summand is nonnegative and the supplied pair contributes one
strictly positive summand.

Hence the all-range weighted-positive Goldbach sector is exactly Strong
Goldbach, not merely a sufficient condition.
-/

/-- An actual prime pair forces strictly positive logarithmic weighted count. -/
theorem weightedCount_pos_of_hasPrimePair
    {N : ℕ}
    (h : FiniteCore.HasPrimePair N) :
    0 < FiniteCore.weightedCount N := by
  classical
  rcases h with ⟨p, q, hp, hq, hpq⟩
  have hqpos : 0 < q := hq.pos
  have hpN : p < N := by
    omega
  have hsub : N - p = q := by
    omega
  unfold FiniteCore.weightedCount
  apply Finset.sum_pos'
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_hrange, hprimes⟩
    rcases hprimes with ⟨hrp, hrq⟩
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hrp.one_le
    have hrq1 : (1 : ℝ) ≤ ((N - r : ℕ) : ℝ) := by
      exact_mod_cast hrq.one_le
    exact mul_nonneg
      (Real.log_nonneg hr1)
      (Real.log_nonneg hrq1)
  · refine ⟨p, ?_, ?_⟩
    · have hq' : Nat.Prime (N - p) := by
        simpa [hsub] using hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpN, ⟨hp, hq'⟩⟩
    · have hlogp : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlogq : 0 < Real.log ((N - p : ℕ) : ℝ) := by
        rw [hsub]
        exact Real.log_pos (by exact_mod_cast hq.one_lt)
      exact mul_pos hlogp hlogq

/-- Pointwise exactness of prime-pair existence and positive weighted count. -/
theorem HAS_PRIME_PAIR_IFF_WEIGHTED_COUNT_POS
    (N : ℕ) :
    FiniteCore.HasPrimePair N ↔ 0 < FiniteCore.weightedCount N := by
  constructor
  · exact weightedCount_pos_of_hasPrimePair
  · exact FiniteCore.pair_of_weightedCount_pos

/-- The project-native Goldbach sector is exactly literal Strong Goldbach. -/
theorem STRONG_GOLDBACH_IFF_ALL_RANGE_WEIGHTED_POSITIVE :
    FiniteCore.StrongGoldbach ↔ GoldbachAllRangeWeightedPositiveSector := by
  constructor
  · intro hGoldbach N h4 heven
    exact weightedCount_pos_of_hasPrimePair (hGoldbach N h4 heven)
  · intro hWeighted N h4 heven
    exact FiniteCore.pair_of_weightedCount_pos (hWeighted N h4 heven)

#print axioms MasterPackage.GoldbachExact.STRONG_GOLDBACH_IFF_ALL_RANGE_WEIGHTED_POSITIVE

end MasterPackage.GoldbachExact
