import CollatzDeltaOne.PotentialImprovement.Spine.Telescope

namespace CollatzDeltaOne.PotentialImprovement

def positivePart (x : ℝ) : ℝ := max 0 x

theorem activeSupport (A B Fx Fu m x u : ℝ)
    (hB : 0 ≤ B)
    (hF : Fx ≤ Fu + m*(x-u))
    (ha : 0 < A-B*Fu) :
    positivePart (A-B*Fu) + B*m*(u-x) ≤
      positivePart (A-B*Fx) := by
  have hm := mul_le_mul_of_nonneg_left hF hB
  unfold positivePart
  rw [max_eq_right ha.le]
  apply le_trans _ (le_max_right 0 (A-B*Fx))
  linarith

theorem inactiveSupport (A B Fx Fu : ℝ)
    (ha : A-B*Fu ≤ 0) :
    positivePart (A-B*Fu) ≤ positivePart (A-B*Fx) := by
  unfold positivePart
  rw [max_eq_left ha]
  exact le_max_left 0 (A-B*Fx)

theorem weightedSupport {ι : Type*} (S : Finset ι)
    (w v g f : ι → ℝ) (x u : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : ∀ i ∈ S, v i + g i*(u-x) ≤ f i) :
    (∑ i ∈ S, w i*v i) + (∑ i ∈ S, w i*g i)*(u-x) ≤
      ∑ i ∈ S, w i*f i := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

end CollatzDeltaOne.PotentialImprovement
