import OddZeta.Uniform10r3.Spine.PsiLimit
import OddZeta.Uniform10r3.Spine.HighCost

/-! The two upper endpoints are 28t and 17t. The jump at 17t contributes
the difference of the Chebyshev functions at 17t and 14t. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

def highSum (t : ℕ) (x : ℝ) : ℝ :=
  -(2*x-1)^2/8 * tail (poleEnd t) 1 (28*t) +
  (4*x-3)/2 * tail (poleEnd t) 1 (17*t) +
  ((poleEnd t : ℝ) + (11-4*x)*((↑(17*t : ℕ) : ℝ) - poleEnd t))/8 *
    (Chebyshev.psi (↑(17*t : ℕ)) - Chebyshev.psi (poleEnd t)) +
  (4*x-11)/8 * tail (poleEnd t) 1 (17*t)

private theorem high_ratio (c : ℕ) :
    Tendsto (fun t => (↑(c*t : ℕ) : ℝ) / (M t : ℝ)) atTop (𝓝 ((c : ℝ) / 20)) := by
  have hc : Tendsto (fun _ : ℕ => (c : ℝ) / 20) atTop (𝓝 ((c : ℝ) / 20)) :=
    tendsto_const_nhds
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hm : (M t : ℝ) ≠ 0 := by exact_mod_cast (show M t ≠ 0 by unfold M; omega)
  change (c : ℝ) / 20 = (↑(c*t : ℕ) : ℝ) / (M t : ℝ)
  apply (eq_div_iff hm).mpr
  unfold M
  push_cast
  ring

private theorem high_tail (c : ℕ) (u : ℝ) (hc : c ≤ 60) (hu : 0 ≤ u)
    (he : (c : ℝ) / 20 = d + u) :
    Tendsto (fun t => tail (poleEnd t) 1 (c*t) / (M t : ℝ)^2) atTop (𝓝 (u^2/2)) := by
  have hb : ∀ᶠ t : ℕ in atTop, c*t ≤ 3 * M t := by
    refine Eventually.of_forall fun t => ?_
    unfold M
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right t hc
  have hh := tail_limit (fun t => c*t) ((c : ℝ)/20) 1 (by decide) (high_ratio c) hb
  simpa only [Nat.cast_one, one_mul, mul_one, he, add_sub_cancel_left, max_eq_left hu] using hh

private theorem high_psi :
    Tendsto (fun t => (Chebyshev.psi (↑(17*t : ℕ)) - Chebyshev.psi (poleEnd t)) /
      (M t : ℝ)) atTop (𝓝 ((1-d)/2)) := by
  have hu : Tendsto (fun t : ℕ => (↑(17*t : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℕ => (t : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro t
    exact_mod_cast (show t ≤ 17*t by omega)
  have hh := ((OddZeta.tendsto_psi_div_atTop.comp hu).mul (high_ratio 17)).sub psi_pole_limit
  rw [one_mul, show (↑(17 : ℕ) : ℝ) / 20 - d = (1-d)/2 by norm_num [d]] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h17 : (↑(17*t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 17*t ≠ 0 by omega)
  change Chebyshev.psi (↑(17*t : ℕ)) / (↑(17*t : ℕ) : ℝ) *
    ((↑(17*t : ℕ) : ℝ) / (M t : ℝ)) - Chebyshev.psi (poleEnd t) / (M t : ℝ) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ h17, sub_div]

private theorem high_jump (x : ℝ) :
    Tendsto (fun t => (((poleEnd t : ℝ) + (11-4*x) *
      ((↑(17*t : ℕ) : ℝ) - poleEnd t))/8) / (M t : ℝ)) atTop
      (𝓝 ((d + (11-4*x)*((1-d)/2))/8)) := by
  have hc : Tendsto (fun _ : ℕ => (d + (11-4*x)*((1-d)/2))/8) atTop
      (𝓝 ((d + (11-4*x)*((1-d)/2))/8)) := tendsto_const_nhds
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hm : (M t : ℝ) ≠ 0 := by exact_mod_cast (show M t ≠ 0 by unfold M; omega)
  apply (eq_div_iff hm).mpr
  unfold poleEnd M d
  push_cast
  ring

theorem high_limit (x : ℝ) :
    Tendsto (fun t => highSum t x / (M t : ℝ)^2) atTop
      (𝓝 (-((2*x-2)^2*(1-d)^2 + (2*x-1)^2*(2*d-1))/16 + classSaving x)) := by
  have h28 := high_tail 28 d (by decide) (by norm_num [d]) (by norm_num [d])
  have h17 := high_tail 17 ((1-d)/2) (by decide) (by norm_num [d]) (by norm_num [d])
  have hh := (((h28.const_mul (-(2*x-1)^2/8)).add
    (h17.const_mul ((4*x-3)/2))).add ((high_jump x).mul high_psi)).add
      (h17.const_mul ((4*x-11)/8))
  rw [highCost_shape x] at hh
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  simp only [highSum, div_eq_mul_inv, ← inv_pow]
  ring

end UniformOddZeta.Distance
