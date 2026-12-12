import OddZeta.Uniform10r3.Spine.Boundary

/-! The finite differentiated Pearson summation has only the upper boundary.
All terms are actual iterated derivatives, without a coefficient oracle. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def endpoint (t j : ℕ) : ℝ := ((M t + 1 + j : ℕ) : ℝ)

def primitiveTerm (r t n : ℕ) (H : ℝ → ℝ) (j : ℕ) :=
  iteratedDeriv n (pearsonPrimitive r t H) (endpoint t j)

def differenceTerm (r t n : ℕ) (H : ℝ → ℝ) (j : ℕ) :=
  iteratedDeriv n (fun y => weight r t y * pearsonDifference r t H y) (endpoint t j)

theorem sum_difference (r t n : ℕ) (H : ℝ → ℝ) (hH : ContDiff ℝ n H)
    (hn : n < r) (N : ℕ) :
    ∑ j ∈ Finset.range N, differenceTerm r t n H j = primitiveTerm r t n H N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, primitiveTerm, endpoint, Nat.add_zero,
      Nat.cast_add, Nat.cast_one, pearson_derivative_boundary r t n hn H hH]
  | succ N ih =>
    have hx : (M t : ℝ) < endpoint t N := by
      unfold endpoint
      exact_mod_cast (show M t < M t + 1 + N by omega)
    rw [Finset.sum_range_succ, ih, differenceTerm, pearson_derivative_step r t n H hH _ hx]
    have he : endpoint t (N+1) = endpoint t N + 1 := by
      unfold endpoint
      push_cast
      ring
    unfold primitiveTerm
    rw [he]
    abel

theorem pearson_at_infinity (r t n : ℕ) (H : ℝ → ℝ) (hH : ContDiff ℝ n H)
    (hn : n < r) (hs : Summable (differenceTerm r t n H))
    (hdec : Tendsto (primitiveTerm r t n H) atTop (𝓝 0)) :
    HasSum (differenceTerm r t n H) 0 := by
  have hu := hs.hasSum.tendsto_sum_nat
  simp_rw [sum_difference r t n H hH hn] at hu
  have he : (∑' j, differenceTerm r t n H j) = 0 := tendsto_nhds_unique hu hdec
  rw [← he]
  exact hs.hasSum

end UniformOddZeta
