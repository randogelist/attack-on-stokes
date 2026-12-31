import CollatzDeltaOne.PotentialImprovement.Spine.ConcreteSupport
import CollatzDeltaOne.PotentialImprovement.Spine.ActiveTangentSum
import CollatzDeltaOne.PotentialImprovement.Spine.RetainedContinuity

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def retainedSlope {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c C D a : ℝ) : ℝ :=
  ∑ i ∈ s, w i*(if 0 < B i-c*analyticF D a then c*analyticSlope C D a else 0)

theorem concreteRetainedTangent {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c C D a b : ℝ)
    (hc : 0 ≤ c) (hC : 0 < C) (hD : 0 < D)
    (ha : (57:ℝ)/100 ≤ a) (hab : a ≤ b)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    retainedMass s w B c D a +
      retainedSlope s w B c C D a*(analyticU C a-analyticU C b) ≤
      retainedMass s w B c D b := by
  have ha' : 0 < a := by linarith
  have hd := sub_nonneg.mpr (analyticU_antitone C a b hC ha' hab)
  have h := concreteSupport C D a b hC hD ha hab
  have hF : analyticF D b ≤ analyticF D a -
      analyticSlope C D a*(analyticU C a-analyticU C b) := by
    calc
      _ ≤ _ := h
      _ = _ := by ring
  exact activeTangentSum s w B c (analyticF D a) (analyticF D b)
    (analyticSlope C D a) (analyticU C a-analyticU C b) hc hd hF hw

end CollatzDeltaOne.PotentialImprovement
