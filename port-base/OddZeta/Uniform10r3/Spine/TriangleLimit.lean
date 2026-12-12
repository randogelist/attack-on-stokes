import OddZeta.Uniform10r3.Spine.ResidueEnergy
import OddZeta.Uniform10r3.Spine.PsiLimit
import OddZeta.Uniform10r3.Spine.LogDistanceLimit

/-! The diagonal, logarithmic part and two omitted multiples determine
the normalized limit of the triangle sum. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

private theorem reduced_parts (A j : ℕ) :
    reduced A j = Real.log j -
      ((if 1 * A < j ∧ 1 ∣ j then ArithmeticFunction.vonMangoldt (j / 1) else 0) +
       (if 2 * A < j ∧ 2 ∣ j then ArithmeticFunction.vonMangoldt (j / 2) else 0)) := by
  by_cases hj : j = 0
  · subst j
    simp [reduced]
  · simp [reduced, hj]

theorem triangle_parts (A N : ℕ) (h : N ≤ 3 * A + 1) :
    triangle (kernel A) N = (N : ℝ) * Chebyshev.psi A + logPart N -
      2 * tail A 1 N - 2 * tail A 2 N := by
  rw [triangle_two A N h]
  unfold logPart tail
  simp only [reduced_parts, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem triangle_limit (N : ℕ → ℕ) (T b : ℝ) (hT : 0 < T)
    (hN : ∀ t, (N t : ℝ) = T * (M t : ℝ) + b)
    (hB : ∀ t, N t ≤ 3 * poleEnd t + 1) :
    Tendsto (fun t => triangle (kernel (poleEnd t)) (N t) / (M t : ℝ)^2 -
      T^2 * Real.log (M t)) atTop (𝓝 (shape T)) := by
  have hm : Tendsto (fun t => (M t : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℕ => (t : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro t
    exact_mod_cast (show t ≤ M t by unfold M; omega)
  have hn : Tendsto (fun t => (N t : ℝ) / (M t : ℝ)) atTop (𝓝 T) := by
    have hz : Tendsto (fun t => b / (M t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    have hh := hz.const_add T
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with t ht
    have hm0 : (M t : ℝ) ≠ 0 := ne_of_gt ht
    change T + b / (M t : ℝ) = (N t : ℝ) / (M t : ℝ)
    rw [hN t, add_div, mul_div_cancel_right₀ _ hm0]
  have hb : ∀ᶠ t : ℕ in atTop, N t ≤ 3 * M t := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    refine (hB t).trans ?_
    unfold poleEnd M
    omega
  have h₁ := (tail_limit N T 1 (by decide) hn hb).const_mul 2
  have h₂ := (tail_limit N T 2 (by decide) hn hb).const_mul 2
  have hh := (((hn.mul psi_pole_limit).add (logPart_limit N T b hT hN)).sub h₁).sub h₂
  have he : T * d + T^2 * (Real.log T - 3/2) -
      2 * ((max (T - (↑(1 : ℕ) : ℝ) * d) 0)^2 / (2 * (↑(1 : ℕ) : ℝ))) -
      2 * ((max (T - (↑(2 : ℕ) : ℝ) * d) 0)^2 / (2 * (↑(2 : ℕ) : ℝ))) = shape T := by
    unfold shape
    norm_num <;> ring
  rw [he] at hh
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  change (N t : ℝ) / (M t : ℝ) * (Chebyshev.psi (poleEnd t) / (M t : ℝ)) +
      (logPart (N t) / (M t : ℝ)^2 - T^2 * Real.log (M t)) -
      2 * (tail (poleEnd t) 1 (N t) / (M t : ℝ)^2) -
      2 * (tail (poleEnd t) 2 (N t) / (M t : ℝ)^2) =
    triangle (kernel (poleEnd t)) (N t) / (M t : ℝ)^2 - T^2 * Real.log (M t)
  rw [triangle_parts (poleEnd t) (N t) (hB t)]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

end UniformOddZeta.Distance
