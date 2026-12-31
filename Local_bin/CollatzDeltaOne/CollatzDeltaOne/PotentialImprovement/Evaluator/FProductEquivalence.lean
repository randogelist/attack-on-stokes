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
  have h0 := fRowNormalize 4240426567740000 4455 16 (K:ℝ) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num only [show (525333:ℝ)*49999999*10^16 = 262666494746670000000000000000 by norm_num, show (1000000:ℝ)*(49999999-4455)*4240426567740000*16 = 3392038928739426408960000000000 by norm_num] at h0
  rw [h0]
  have h1 := fRowNormalize 3954077228910000 5967 8 (K:ℝ) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num only [show (525333:ℝ)*49999999*10^16 = 262666494746670000000000000000 by norm_num, show (1000000:ℝ)*(49999999-5967)*3954077228910000*8 = 1581442108100782920960000000000 by norm_num] at h1
  rw [h1]
  have h2 := fRowNormalize 3430082547040000 7977 4 (K:ℝ) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num only [show (525333:ℝ)*49999999*10^16 = 262666494746670000000000000000 by norm_num, show (1000000:ℝ)*(49999999-7977)*3430082547040000*4 = 685907048613758859520000000000 by norm_num] at h2
  rw [h2]
  have h3 := fRowNormalize 3254308586830000 10654 2 (K:ℝ) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num only [show (525333:ℝ)*49999999*10^16 = 262666494746670000000000000000 by norm_num, show (1000000:ℝ)*(49999999-10654)*3254308586830000*2 = 325361509367014652700000000000 by norm_num] at h3
  rw [h3]
  have h4 := fRowNormalize 3561871668920000 14225 1 (K:ℝ) (by norm_num) (by norm_num) (by norm_num) hk
  norm_num only [show (525333:ℝ)*49999999*10^16 = 262666494746670000000000000000 by norm_num, show (1000000:ℝ)*(49999999-14225)*3561871668920000*1 = 178042912259637944080000000000 by norm_num] at h4
  rw [h4]
  unfold analyticF normD
  simp only [mul_pow, pow_one, one_mul]
  try ac_rfl
  all_goals try ring

end CollatzDeltaOne.PotentialImprovement.Evaluator
