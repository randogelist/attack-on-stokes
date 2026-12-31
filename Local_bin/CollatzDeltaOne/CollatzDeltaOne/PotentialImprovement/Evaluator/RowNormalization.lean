import CollatzDeltaOne.PotentialImprovement.Evaluator.AnalyticNormalization

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem uRowNormalize (a b w K : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hK : 0 < K) :
    a*1000000/(10000*b*(1000000+w*K)) =
      (a/(10000*b))/(1+w*(K/1000000)) := by
  have h1 : 1000000+w*K ≠ 0 := by positivity
  have h2 : 1+w*(K/1000000) ≠ 0 := by positivity
  field_simp [ne_of_gt hb,h1,h2] <;> ring

theorem fRowNormalize (a e w K : ℝ)
    (ha : 0 < a) (he : e < 49999999) (hw : 0 < w) (hK : 0 < K) :
    525333*49999999*10^16*(1000000+w*K)/
      (1000000*(49999999-e)*a*w*K) =
      normFactor a e*((1+w*(K/1000000))/(w*(K/1000000))) := by
  have he' : 49999999-e ≠ 0 := ne_of_gt (sub_pos.mpr he)
  unfold normFactor
  field_simp [ne_of_gt ha,he',ne_of_gt hw,ne_of_gt hK] <;> ring

end CollatzDeltaOne.PotentialImprovement.Evaluator
