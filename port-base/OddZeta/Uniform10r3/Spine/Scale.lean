import OddZeta.Uniform10r3.Spine.Hankel

/-! Scale normalization for both rate estimates. A power Q^K of any
fixed denominator has zero logarithmic cost on the quadratic scale. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem halfDegree_eq (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    (halfDegree r t : ℝ) = C (ratio r) * ((r : ℝ) * M t) := by
  have hp : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have he : 2 * (halfDegree r t : ℝ) + (r : ℝ) * M t = (cutoff r : ℝ) * poleEnd t := by
    exact_mod_cast degree_identity r t hr h3
  have ha : (poleEnd t : ℝ) = d * M t := by
    unfold poleEnd M d
    push_cast
    ring
  rw [ha] at he
  have hh : C (ratio r) * ((r : ℝ) * M t) =
      ((cutoff r : ℝ) * (d * M t) - (r : ℝ) * M t) / 2 := by
    unfold C ratio
    field_simp <;> ring
  rw [hh]
  linarith only [he]

theorem scale_tendsto (r : ℕ) (h3 : 3 ≤ r) :
    Tendsto (fun t => (r : ℝ) * M t) atTop atTop := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  apply Tendsto.const_mul_atTop hp
  unfold M
  simp only [Nat.cast_mul]
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < (↑(20 : ℕ) : ℝ))
    tendsto_natCast_atTop_atTop

theorem size_ratio_tendsto (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    Tendsto (fun t => (size r t : ℝ) / ((r : ℝ) * M t)) atTop (𝓝 (C (ratio r))) := by
  have hp : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hz : Tendsto (fun t => (1 - (defect r : ℝ)) / ((r : ℝ) * M t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (scale_tendsto r h3)
  have hh := hz.const_add (C (ratio r))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hm : (M t : ℝ) ≠ 0 := by
    exact_mod_cast (show M t ≠ 0 by unfold M; omega)
  have he : (size r t : ℝ) + defect r = (halfDegree r t : ℝ) + 1 := by
    exact_mod_cast (size_exact r t hr h3 ht).1
  rw [halfDegree_eq r t hr h3] at he
  field_simp
  linarith only [he]

theorem fixed_denominator_cost (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (Q : ℕ) :
    Tendsto (fun t => Real.log ((Q : ℝ) ^ size r t) / ((r : ℝ) * M t)^2)
      atTop (𝓝 0) := by
  have hh := ((size_ratio_tendsto r hr h3).mul_const (Real.log Q)).div_atTop
    (scale_tendsto r h3)
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  simp only [Real.log_pow, div_eq_mul_inv, inv_pow]
  ring

end UniformOddZeta
