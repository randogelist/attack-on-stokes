import OddZeta.Uniform10r3.Spine.DistanceSum

/-! A centered rectangle of distances is a difference of two square sums. -/
namespace UniformOddZeta.Distance

/-- Reflect both indices to identify the right strip with the
off-diagonal block of the larger square. -/
private theorem right_strip (w : ℕ → ℝ) (D L : ℕ) :
    (∑ i ∈ Finset.range D, ∑ j ∈ Finset.range L,
      w (Nat.dist (D + L + i) (D + j))) =
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range D, w (Nat.dist (D + i) j) := by
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_range_reflect
    (fun i => ∑ j ∈ Finset.range L, w (Nat.dist (D + L + i) (D + j))) D]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect
    (fun j => w (Nat.dist (D + L + (D - 1 - i)) (D + j))) L]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  apply congrArg w
  unfold Nat.dist
  omega

theorem distance_cross (w : ℕ → ℝ) (D L : ℕ) :
    (∑ i ∈ Finset.range (D + L + D), ∑ j ∈ Finset.range L,
      w (Nat.dist i (D + j))) =
    triangle w (D + L) - triangle w D := by
  have hsq : triangle w (D + L) =
      (∑ i ∈ Finset.range (D + L), ∑ j ∈ Finset.range D, w (Nat.dist i j)) +
      (∑ i ∈ Finset.range (D + L), ∑ j ∈ Finset.range L, w (Nat.dist i (D + j))) := by
    unfold triangle
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_range_add (fun j => w (Nat.dist i j)) D L
  have hleft : (∑ i ∈ Finset.range (D + L), ∑ j ∈ Finset.range D,
      w (Nat.dist i j)) = triangle w D +
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range D, w (Nat.dist (D + i) j) :=
    Finset.sum_range_add (fun i => ∑ j ∈ Finset.range D, w (Nat.dist i j)) D L
  rw [Finset.sum_range_add _ (D + L) D, hsq, hleft, right_strip]
  abel

end UniformOddZeta.Distance
