import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticUMonotone
import CollatzDeltaOne.PotentialImprovement.Spine.FactoredFDerivative

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def retainedMass {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c D k : ℝ) : ℝ :=
  ∑ i ∈ s, w i*max 0 (B i-c*analyticF D k)

theorem retainedMass_continuousAt {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c D k : ℝ) (hk : 0 < k) :
    ContinuousAt (retainedMass s w B c D) k := by
  classical
  have hf := (factoredFDerivative D k hk).continuousAt
  unfold retainedMass
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuousAt_const.mul
      (continuousAt_const.max (continuousAt_const.sub (continuousAt_const.mul hf)))).add ih

theorem analyticA_continuousAt (k : ℝ) (hk : 0 < k) :
    ContinuousAt analyticA k := by
  unfold analyticA
  have h16 : 1+16*k ≠ 0 := by positivity
  have h8 : 1+8*k ≠ 0 := by positivity
  have h4 : 1+4*k ≠ 0 := by positivity
  have h2 : 1+2*k ≠ 0 := by positivity
  have h1 : 1+k ≠ 0 := by positivity
  fun_prop

theorem analyticWeight_continuousAt (C k : ℝ) (hk : 0 < k) :
    ContinuousAt (fun x => 33*analyticA x*analyticU C x) k := by
  exact (continuousAt_const.mul (analyticA_continuousAt k hk)).mul
    (factoredUDerivative C k hk).continuousAt

end CollatzDeltaOne.PotentialImprovement
