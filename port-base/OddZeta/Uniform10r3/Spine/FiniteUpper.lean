import OddZeta.Uniform10r3.Spine.Truncation
import OddZeta.Uniform10r3.Spine.Scale

/-! A uniform bound on the finite truncations suffices. The exact error
factor exp(B M log M) is affordable for any fixed B depending on r. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def FiniteUpper (r : ℕ) : Prop :=
  ∃ B : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t, ∀ᶠ N : ℕ in atTop,
    |(truncBlock r t I J N).det| ≤ Real.exp
      (((r : ℝ) * M t)^2 * (analyticRate (ratio r) -
        2 * C (ratio r)^2 * Real.log (M t)) + B * M t * Real.log (M t))

theorem log_cost_vanish (r : ℕ) (B : ℝ) :
    Tendsto (fun t => B * (M t : ℝ) * Real.log (M t) / ((r : ℝ) * M t)^2)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun t => (M t : ℝ)) atTop atTop := by
    unfold M
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < (↑(20:ℕ):ℝ))
      tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun t => Real.log (M t) / (M t : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hm
  have hh := hl.const_mul (B / (r : ℝ)^2)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h0 : (M t : ℝ) ≠ 0 := by exact_mod_cast (show M t ≠ 0 by unfold M; omega)
  by_cases h : (r:ℝ) = 0
  · simp [h]
  field_simp <;> ring

theorem finite_upper_limit (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (h : FiniteUpper r) :
    ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t, delta r t I J ≠ 0 →
      scaledLog r t (delta r t I J) ≤ analyticRate (ratio r) + 1 / 1000 := by
  obtain ⟨B,hB⟩ := h
  have he : ∀ᶠ t : ℕ in atTop,
      B * (M t : ℝ) * Real.log (M t) / ((r : ℝ) * M t)^2 < 1 / 1000 :=
    (log_cost_vanish r B).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))
  filter_upwards [hB, he, eventually_ge_atTop 1] with t ht he' ht'
  intro I J hn
  have hm : 0 < (M t : ℝ) := by exact_mod_cast (show 0 < M t by unfold M; omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hq : 0 < ((r:ℝ)*M t)^2 := by positivity
  have hb := (Real.log_le_iff_le_exp (abs_pos.mpr hn)).mpr
    (trunc_bound r t hr h3 I J _ (ht I J))
  have hl := div_le_div_of_nonneg_right hb hq.le
  rw [add_div, mul_div_cancel_left₀ _ hq.ne'] at hl
  unfold scaledLog
  linarith only [hl,he']

end UniformOddZeta
