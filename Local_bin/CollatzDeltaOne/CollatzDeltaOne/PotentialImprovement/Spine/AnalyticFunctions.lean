import CollatzDeltaOne.PotentialImprovement.Spine.ParametricRatio

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def analyticU (C k : ℝ) : ℝ :=
  C / (((1+16*k)*(1+8*k)*(1+4*k)*(1+2*k)*(1+k))^33)

noncomputable def analyticF (D k : ℝ) : ℝ :=
  D * ((1+16*k)/(16*k))^16 * ((1+8*k)/(8*k))^8 *
    ((1+4*k)/(4*k))^4 * ((1+2*k)/(2*k))^2 * ((1+k)/k)

noncomputable def analyticA (k : ℝ) : ℝ :=
  16/(1+16*k)+8/(1+8*k)+4/(1+4*k)+2/(1+2*k)+1/(1+k)

theorem analyticU_pos (C k : ℝ) (hC : 0 < C) (hk : 0 < k) :
    0 < analyticU C k := by
  unfold analyticU
  positivity

theorem analyticF_pos (D k : ℝ) (hD : 0 < D) (hk : 0 < k) :
    0 < analyticF D k := by
  unfold analyticF
  positivity

theorem analyticA_first (k : ℝ) (hk : 0 < k) :
    16/(1+16*k) ≤ analyticA k := by
  unfold analyticA
  have h8 : 0 ≤ (8 : ℝ)/(1+8*k) := by positivity
  have h4 : 0 ≤ (4 : ℝ)/(1+4*k) := by positivity
  have h2 : 0 ≤ (2 : ℝ)/(1+2*k) := by positivity
  have h1 : 0 ≤ (1 : ℝ)/(1+k) := by positivity
  linarith

end CollatzDeltaOne.PotentialImprovement
