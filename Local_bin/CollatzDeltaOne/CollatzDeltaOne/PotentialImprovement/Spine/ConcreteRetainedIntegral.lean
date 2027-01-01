import CollatzDeltaOne.PotentialImprovement.Spine.ConcreteRetainedTangent
import CollatzDeltaOne.PotentialImprovement.Spine.ParametricIntegral

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement

theorem concreteRetainedIntegral {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c C D a b : ℝ)
    (hc : 0 ≤ c) (hC : 0 < C) (hD : 0 < D)
    (ha : (57:ℝ)/100 ≤ a) (hab : a ≤ b)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    retainedMass s w B c D a*(analyticU C a-analyticU C b) +
      retainedSlope s w B c C D a/2*(analyticU C a-analyticU C b)^2 ≤
      ∫ x in a..b, retainedMass s w B c D x*(33*analyticA x*analyticU C x) := by
  let S := retainedMass s w B c D
  let G := retainedSlope s w B c C D a
  let V : ℝ → ℝ := fun x => -33*analyticA x*analyticU C x
  have ha' : 0 < a := by linarith
  have hp : ∀ x ∈ Set.uIcc a b, 0 < x := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact ha'.trans_le hx.1
  have hU : ∀ x ∈ Set.uIcc a b, HasDerivAt (analyticU C) (V x) x :=
    fun x hx => factoredUDerivative C x (hp x hx)
  have hV : ∀ x ∈ Set.Icc a b, V x ≤ 0 := by
    intro x hx
    have hk := ha'.trans_le hx.1
    have h := analyticU_deriv_nonpos C x hC hk
    rw [(factoredUDerivative C x hk).deriv] at h
    exact h
  have hS : ∀ x ∈ Set.Icc a b, S a+G*(analyticU C a-analyticU C x) ≤ S x :=
    fun x hx => concreteRetainedTangent s w B c C D a x hc hC hD ha hx.1 hw
  have hW : ContinuousOn (fun x => -V x) (Set.uIcc a b) := by
    intro x hx
    have he : (fun y => -V y) = (fun y => 33*analyticA y*analyticU C y) := by
      funext y
      dsimp [V]
      ring
    rw [he]
    exact (analyticWeight_continuousAt C x (hp x hx)).continuousWithinAt
  have hSc : ContinuousOn S (Set.uIcc a b) :=
    fun x hx => (retainedMass_continuousAt s w B c D x (hp x hx)).continuousWithinAt
  have hUc : ContinuousOn (analyticU C) (Set.uIcc a b) :=
    fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => S x*(-V x)) volume a b :=
    (hSc.mul hW).intervalIntegrable
  have hj : ContinuousOn (fun x => (S a+G*(analyticU C a-analyticU C x))*(-V x)) (Set.uIcc a b) :=
    (continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub hUc))).mul hW
  have h := parametricIntegral (analyticU C) S V a b (S a) G hab hU hV hS hi hj.intervalIntegrable
  convert h using 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp [S,V]
  ring

end CollatzDeltaOne.PotentialImprovement
