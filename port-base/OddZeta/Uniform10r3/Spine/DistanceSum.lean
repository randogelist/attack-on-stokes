import Mathlib

/-! Count the entries on each diagonal of a square array of distances. -/
namespace UniformOddZeta.Distance

noncomputable def triangle (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w (Nat.dist i j)

private theorem edge_sum (w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, w (Nat.dist i N)) =
      ∑ d ∈ Finset.range (N+1), (if d = 0 then 0 else w d) := by
  rw [Finset.sum_range_succ', if_pos (rfl : (0 : ℕ) = 0), add_zero]
  rw [← Finset.sum_range_reflect (fun j => if j+1 = 0 then 0 else w (j+1)) N]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [if_neg (show N - 1 - i + 1 ≠ 0 by omega), Nat.dist_eq_sub_of_le hi'.le,
    show N - 1 - i + 1 = N - i by omega]

private theorem triangle_step (w : ℕ → ℝ) (N : ℕ) :
    triangle w (N+1) = triangle w N + w 0 +
      2 * ∑ d ∈ Finset.range (N+1), (if d = 0 then 0 else w d) := by
  have hs : (∑ j ∈ Finset.range N, w (Nat.dist N j)) =
      ∑ j ∈ Finset.range N, w (Nat.dist j N) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.dist_comm]
  rw [← edge_sum]
  unfold triangle
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.dist_self]
  rw [hs]
  ring

private theorem weighted_step (v : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Finset.range (N+1), (((N+1 : ℕ) : ℝ) - d) * v d) =
      (∑ d ∈ Finset.range N, ((N : ℝ) - d) * v d) +
        ∑ d ∈ Finset.range (N+1), v d := by
  have he : (∑ d ∈ Finset.range (N+1), ((N : ℝ) - d) * v d) =
      ∑ d ∈ Finset.range N, ((N : ℝ) - d) * v d := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, add_zero]
  rw [← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  ring

theorem triangle_expansion (w : ℕ → ℝ) (N : ℕ) :
    triangle w N = (N : ℝ) * w 0 +
      2 * ∑ d ∈ Finset.range N, ((N : ℝ) - d) * (if d = 0 then 0 else w d) := by
  induction N with
  | zero => simp [triangle]
  | succ N ih =>
    rw [triangle_step, ih, weighted_step (fun d => if d = 0 then 0 else w d) N]
    push_cast
    ring

end UniformOddZeta.Distance
