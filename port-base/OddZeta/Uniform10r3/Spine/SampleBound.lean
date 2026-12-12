import OddZeta.Uniform10r3.Spine.SampleDet
import OddZeta.Uniform10r3.Spine.Samples

/-! The two maximal sample determinants can occur at different points.
Each is bounded separately by putting the same selection on both sides
of the reciprocal estimate. -/
noncomputable section
namespace UniformOddZeta.Sampling

def scaledCost (r t : ℕ) : ℝ :=
  ((((2:ℝ)^(size r t))^((defect r)^2))^2 *
    Real.exp (Fourier.circleCost (size r t) (M t) ((r:ℝ) * M t) (ratio r))) /
      ((M t:ℝ)^(size r t * (size r t-1)))^2

theorem sample_square {r t : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (I : Pick r t) (N : ℕ) (u : Fin (size r t) → Point t N) :
    ‖(columns (samples I N) u).det‖^2 ≤ scaledCost r t := by
  let a := fun i => endpoint t (u i).1.val
  let b := fun i => (u i).2.val
  let E := fun i => fieldTerm r t (u i).1.val
  let z := fun i => node (u i)
  have hm : (1:ℝ) ≤ M t := by exact_mod_cast (show 1 ≤ M t by unfold M; omega)
  have hp : (0:ℝ) < M t := zero_lt_one.trans_le hm
  have ha (i) : (M t:ℝ) + 1 ≤ a i := by
    unfold a endpoint
    exact_mod_cast (show M t + 1 ≤ M t + 1 + (u i).1.val by omega)
  have hb (i) : ‖b i‖ ≤ ((M t:ℝ)⁻¹)^3 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, rad, b] using (u i).2.property
  have h := picked_alternants r t hr h3 ht I I a b ha hb
  have hd : (M t:ℝ)^(2 * ∑ i, reversed I i) * ‖(columns (samples I N) u).det‖ =
      Real.exp ((∑ j, E j) / 2) *
        ‖(Alternant.powers (reversed I) (fun j => Fourier.reciprocal (M t) (a j) (b j))).det‖ :=
    sample_det I z E (fun j => node_ne (u j) ht)
  have he : (∑ j, E j) =
      (r:ℝ) * M t * ∑ j, Fourier.quartic (ratio r) (((M t:ℝ)/a j)^2) := by
    rw [Finset.mul_sum] <;> rfl
  unfold scaledCost
  rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
  have hl := pow_le_pow_right₀ hm (reversed_sum I)
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) 2).trans ?_
  rw [hd, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, he, sq ‖_‖, mul_comm]
  exact h


theorem determinant_from_weight (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (I J : Pick r t) (N : ℕ) (hn : 1 ≤ N) (b : ℕ → ℝ)
    (hb : ∀ m, 0 ≤ b m) (hw : ∀ m, circleWeight r t m (b m)) :
    |(truncBlock r t I J N).det| ≤ (Nat.factorial (size r t) : ℝ) *
      ((rad t)⁻¹^(r-1) * ∑ m ∈ Finset.range N, b m)^(size r t) * scaledCost r t := by
  have hp := (rad_spec t ht).1
  have hsum : 0 ≤ ∑ m ∈ Finset.range N, b m :=
    Finset.sum_nonneg fun m _ => hb m
  rw [← complexTrunc_norm]
  exact sample_det_square _ _ _ _ _ (continuous_samples I N ht) (continuous_samples J N ht)
    (mul_nonneg (by positivity) hsum) (by unfold scaledCost; positivity)
    (finite_comparison I J N ht hn b hb hw) (sample_square hr h3 ht I N)
    (sample_square hr h3 ht J N)

#print axioms UniformOddZeta.Sampling.determinant_from_weight
end UniformOddZeta.Sampling
