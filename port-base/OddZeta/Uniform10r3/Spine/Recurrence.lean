import OddZeta.Uniform10r3.Spine.Summability
import OddZeta.Uniform10r3.Spine.Telescope

/-! A polynomial representative of the Pearson difference with a vanishing
upper boundary gives an actual relation among the Hankel moments. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem pearson_relation (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (H : ℝ → ℝ) (hH : ContDiff ℝ (↑(r - 1 : ℕ)) H)
    (S : Finset ℕ) (c : ℕ → ℝ) (hS : ∀ e ∈ S, e ≤ 2 * halfDegree r t)
    (hrep : ∀ x : ℝ, (M t : ℝ) < x →
      pearsonDifference r t H x = ∑ e ∈ S, c e * (x ^ 2) ^ e)
    (hdec : Tendsto (primitiveTerm r t (r - 1) H) atTop (𝓝 0)) :
    ∑ e ∈ S, c e * moment r t e = 0 := by
  let f := fun (e : ℕ) (x : ℝ) => c e * (weight r t x * (x ^ 2) ^ e)
  have he (j : ℕ) : ∑ e ∈ S, c e * summand r t e j =
      differenceTerm r t (r - 1) H j / (Nat.factorial (r-1) : ℝ) := by
    have hx : (M t : ℝ) < endpoint t j := by
      unfold endpoint
      exact_mod_cast (show M t < M t + 1 + j by omega)
    have hloc : (fun y => weight r t y * pearsonDifference r t H y) =ᶠ[𝓝 (endpoint t j)]
        (fun y => ∑ e ∈ S, f e y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [hrep y hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold f
      ring
    have hc (e : ℕ) (_ : e ∈ S) : ContDiffAt ℝ (↑(r - 1 : ℕ)) (f e) (endpoint t j) := by
      have hg := smooth_G r t (r - 1) (endpoint t j) hx
      have hw : weight r t = fun x => x * pearsonG r t x := funext (weight_eq_pearson r t)
      unfold f
      rw [hw]
      fun_prop
    rw [differenceTerm, hloc.iteratedDeriv_eq (r - 1), iteratedDeriv_fun_sum hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold f
    rw [iteratedDeriv_const_mul_field]
    unfold summand endpoint
    rw [mul_div_assoc]
  have hs := (hasSum_linear_combination r t hr h3 S c hS).tendsto_sum_nat
  simp_rw [he, ← Finset.sum_div, sum_difference r t (r - 1) H hH (by omega)] at hs
  have ht := hdec.div_const (Nat.factorial (r-1) : ℝ)
  rw [zero_div] at ht
  exact tendsto_nhds_unique hs ht

end UniformOddZeta
