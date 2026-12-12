import OddZeta.Uniform10r3.Spine.Summability

/-! Passing a uniform bound on the finite sums to the chosen Hankel minor. -/
noncomputable section
namespace UniformOddZeta

open Filter
open scoped Topology

def truncBlock (r t : ℕ) (I J : Pick r t) (N : ℕ) :
    Matrix (Fin (size r t)) (Fin (size r t)) ℝ :=
  Matrix.of fun i j => ∑ m ∈ Finset.range N, summand r t ((I i).val + (J j).val) m

theorem trunc_entry_tendsto (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (I J : Pick r t)
    (i j : Fin (size r t)) :
    Tendsto (fun N => truncBlock r t I J N i j) atTop (𝓝 (block r t I J i j)) := by
  have hi := (I i).isLt
  have hj := (J j).isLt
  exact (hasSum_moment r t ((I i).val + (J j).val) hr h3 (by omega)).tendsto_sum_nat

/-- Continuity of the finite determinant, applied to all entry limits at once. -/
theorem trunc_det_tendsto (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (I J : Pick r t) :
    Tendsto (fun N => (truncBlock r t I J N).det) atTop (𝓝 (delta r t I J)) := by
  have hentries :
      Tendsto (fun N i j => truncBlock r t I J N i j) atTop
        (𝓝 (fun i j => block r t I J i j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      trunc_entry_tendsto r t hr h3 I J i j
  have hdet : Continuous (fun X : Fin (size r t) → Fin (size r t) → ℝ =>
      (Matrix.of X).det) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  exact (hdet.tendsto (fun i j => block r t I J i j)).comp hentries

theorem trunc_bound (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (I J : Pick r t) (B : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, |(truncBlock r t I J N).det| ≤ B) :
    |delta r t I J| ≤ B :=
  le_of_tendsto (trunc_det_tendsto r t hr h3 I J).abs h

end UniformOddZeta
