import CollatzDeltaOne.PotentialImprovement.Evaluator.ProductNormalization

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxRecDepth 10000 in
theorem fProductEquivalence (K : ℕ) (hK : 0 < K) :
    exactProduct (fRows K) = analyticF normD ((K:ℝ)/1000000) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  unfold fRows rows
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    exactProduct_append, exactProduct_replicate, exactProduct,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  norm_num only [Nat.reduceSub]
  rw [fRowNormalize _ 4455 _ _ (by norm_num) (by norm_num) (by norm_num) hk,
      fRowNormalize _ 5967 _ _ (by norm_num) (by norm_num) (by norm_num) hk,
      fRowNormalize _ 7977 _ _ (by norm_num) (by norm_num) (by norm_num) hk,
      fRowNormalize _ 10654 _ _ (by norm_num) (by norm_num) (by norm_num) hk,
      fRowNormalize _ 14225 _ _ (by norm_num) (by norm_num) (by norm_num) hk]
  unfold analyticF normD
  simp only [mul_pow, pow_one, one_mul]
  ac_rfl

end CollatzDeltaOne.PotentialImprovement.Evaluator
