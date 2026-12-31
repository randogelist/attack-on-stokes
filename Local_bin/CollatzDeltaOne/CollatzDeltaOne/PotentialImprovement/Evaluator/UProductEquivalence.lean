import CollatzDeltaOne.PotentialImprovement.Evaluator.ProductNormalization

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem uProductEquivalence (K : ℕ) (hK : 0 < K) :
    (exactProduct (uRows K))^33 = analyticU normC ((K:ℝ)/1000000) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  unfold uRows rows
  simp only [List.map_cons, List.map_nil, exactProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_one]
  rw [uRowNormalize _ _ _ _ (by norm_num) (by norm_num) hk,
      uRowNormalize _ _ _ _ (by norm_num) (by norm_num) hk,
      uRowNormalize _ _ _ _ (by norm_num) (by norm_num) hk,
      uRowNormalize _ _ _ _ (by norm_num) (by norm_num) hk,
      uRowNormalize _ _ _ _ (by norm_num) (by norm_num) hk]
  unfold analyticU normC
  rw [← div_pow]
  congr 1
  simp only [one_mul]
  field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement.Evaluator
