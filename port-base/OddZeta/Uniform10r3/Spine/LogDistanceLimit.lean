import OddZeta.Uniform10r3.Spine.LogDistanceSum
import OddZeta.Uniform10r3.Spine.Scale

/-! A fixed affine displacement of the number of nodes changes the
coefficient of log M by a term of order 1/M. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

set_option maxHeartbeats 600000 in
theorem logPart_limit (N : ℕ → ℕ) (T b : ℝ) (hT : 0 < T)
    (hN : ∀ t, (N t : ℝ) = T * (M t : ℝ) + b) :
    Tendsto (fun t => logPart (N t) / (M t : ℝ)^2 - T^2 * Real.log (M t))
      atTop (𝓝 (T^2 * (Real.log T - 3/2))) := by
  have hm : Tendsto (fun t => (M t : ℝ)) atTop atTop := by
    unfold M
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < (↑(20 : ℕ) : ℝ))
      tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun t => Real.log (M t) / (M t : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hm
  let R (t : ℕ) := (N t : ℝ) / (M t : ℝ)
  have hR : Tendsto R atTop (𝓝 T) := by
    have hz : Tendsto (fun t => b / (M t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    have hh := hz.const_add T
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with t ht
    have hm0 : (M t : ℝ) ≠ 0 := ne_of_gt ht
    change T + b / (M t : ℝ) = (N t : ℝ) / (M t : ℝ)
    rw [hN t, add_div, mul_div_cancel_right₀ _ hm0]
  have hpos : ∀ᶠ t : ℕ in atTop, (M t : ℝ) ≠ 0 ∧ (N t : ℝ) ≠ 0 := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hR.eventually (lt_mem_nhds hT)] with t ht hr
    refine ⟨ne_of_gt ht, ?_⟩
    intro he
    have hh : 0 < R t := hr
    simp [R, he] at hh
  have hlog := hR.log hT.ne'
  have hv : Tendsto (fun t => (Real.log (N t) + 1) / (M t : ℝ)) atTop (𝓝 0) := by
    have hh := (((hlog.add_const 1).div_atTop hm).add hl)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with t ht
    change (Real.log (R t) + 1) / (M t : ℝ) + Real.log (M t) / (M t : ℝ) = _
    unfold R
    rw [Real.log_div ht.2 ht.1]
    ring
  let E (t : ℕ) := (logPart (N t) - (N t : ℝ)^2 * (Real.log (N t) - 3/2)) /
    (M t : ℝ)^2
  have he : Tendsto E atTop (𝓝 0) := by
    have hb := (hR.const_mul 8).mul hv
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos] with t ht
    have hn : 1 ≤ N t := by
      have hn0 : N t ≠ 0 := by exact_mod_cast ht.2
      omega
    change ‖E t‖ ≤ 8 * R t * ((Real.log (N t) + 1) / (M t : ℝ))
    unfold E R
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (M t : ℝ))]
    refine (div_le_div_of_nonneg_right (logPart_bound (N t) hn) (sq_nonneg (M t : ℝ))).trans ?_
    apply le_of_eq
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hmain := (((hR.pow 2).mul (hlog.sub_const (3/2))).add
    (((hR.add_const T).const_mul b).mul hl)).add he
  rw [mul_zero, add_zero, add_zero] at hmain
  apply hmain.congr'
  filter_upwards [hpos] with t ht
  change (R t)^2 * (Real.log (R t) - 3/2) +
    b * (R t + T) * (Real.log (M t) / (M t : ℝ)) + E t = _
  unfold R E
  rw [Real.log_div ht.2 ht.1, hN t]
  field_simp [ht.1] <;> ring

end UniformOddZeta.Distance
