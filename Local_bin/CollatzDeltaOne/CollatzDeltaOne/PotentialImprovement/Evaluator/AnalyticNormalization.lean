import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedRows
import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticFunctions

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

noncomputable def normC : ℝ :=
  ((4240426567740000/(10000*34452295557:ℝ)) *
   (3954077228910000/(10000*58900905229:ℝ)) *
   (3430082547040000/(10000*90651990772:ℝ)) *
   (3254308586830000/(10000*135214522107:ℝ)) *
   (3561871668920000/(10000*209219475168:ℝ)))^33

noncomputable def normFactor (a e : ℝ) : ℝ :=
  525333*49999999*10^10/((49999999-e)*a)

noncomputable def normD : ℝ :=
  (1/64:ℝ)*(727867648158/10^12:ℝ)^32 *
  (normFactor 4240426567740000 4455)^16 *
  (normFactor 3954077228910000 5967)^8 *
  (normFactor 3430082547040000 7977)^4 *
  (normFactor 3254308586830000 10654)^2 *
  normFactor 3561871668920000 14225

theorem normC_pos : 0 < normC := by
  unfold normC
  positivity

theorem normFactor_pos (a e : ℝ) (ha : 0 < a) (he : e < 49999999) :
    0 < normFactor a e := by
  unfold normFactor
  have h : 0 < 49999999-e := sub_pos.mpr he
  positivity

theorem normD_pos : 0 < normD := by
  unfold normD
  have h1 := normFactor_pos 4240426567740000 4455 (by norm_num) (by norm_num)
  have h2 := normFactor_pos 3954077228910000 5967 (by norm_num) (by norm_num)
  have h3 := normFactor_pos 3430082547040000 7977 (by norm_num) (by norm_num)
  have h4 := normFactor_pos 3254308586830000 10654 (by norm_num) (by norm_num)
  have h5 := normFactor_pos 3561871668920000 14225 (by norm_num) (by norm_num)
  positivity

end CollatzDeltaOne.PotentialImprovement.Evaluator
