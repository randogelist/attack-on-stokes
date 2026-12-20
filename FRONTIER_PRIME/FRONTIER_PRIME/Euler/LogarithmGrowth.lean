import FRONTIER_PRIME.Euler.Growth
import FRONTIER_PRIME.Euler.GenusGrowth
import FRONTIER_PRIME.Euler.LogarithmCircle
import Mathlib.Analysis.SpecificLimits.Normed

/-! No independent logarithmic growth hypothesis is needed. The leading
constant of the quadratic bound for the product tends to zero, and
the numerator is controlled on the original dyadic circles. -/
namespace FrontierPrime.Expanded
open Filter
open scoped Topology
set_option autoImplicit false

private theorem dyadic_subquadratic (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * ((n : ℝ) + 1) ≤ ε * (2 : ℝ)^n := by
  have ht : Tendsto (fun n : ℕ => A * (((n : ℝ) + 1) / (2 : ℝ)^n)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2))).const_mul A
    simpa only [pow_one, pow_zero, zero_add, mul_zero, add_div] using h
  filter_upwards [ht.eventually_le_const he] with n hn
  rw [← mul_div_assoc] at hn
  exact (div_le_iff₀ (by positivity)).mp hn

theorem genus_log_subquadratic {Q g : ℂ → ℂ} {ι : Type*} (ρ : ι → ℂ)
    (hs : Summable (fun i => (‖ρ i‖⁻¹)^2))
    (hd : Differentiable ℂ Q) (hg : DyadicGrowth Q)
    (hp : Differentiable ℂ (fun z => ∏' i, genusFactor (ρ i) z))
    (hdg : Differentiable ℂ g)
    (he : ∀ z, Q z = Complex.exp (g z) * ∏' i, genusFactor (ρ i) z) :
    SubquadraticRealPart g := by
  obtain ⟨A,hA,hQ⟩ := hg
  have h0 : (∏' i, genusFactor (ρ i) (0 : ℂ)) = 1 := by simp [genusFactor]
  intro ε hε r hr
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have ht' : Tendsto (fun n : ℕ => (2 : ℝ)^(n+2)) atTop atTop :=
    ht.comp (tendsto_add_atTop_nat 2)
  obtain ⟨n,h1,h2,h3⟩ := ((dyadic_subquadratic (A + |(g 0).re|)
    (show 0 < ε / 40 by positivity)).and ((ht.eventually (eventually_ge_atTop (2 * r))).and
      (ht'.eventually (genus_growth ρ hs (ε / 640) (by positivity))))).exists
  let t := (2 : ℝ)^n
  have ht0 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ)^(n+2) = 4 * t := by unfold t; rw [pow_add]; ring
  have hbig : 1 ≤ ((n : ℝ)+1) * t := one_le_mul_of_one_le_of_one_le (by simp) ht0
  have hmain : A * ((n : ℝ)+1) * t + |(g 0).re| ≤ ε / 40 * t^2 := by
    have h := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans ht0)
    change (A + |(g 0).re|) * ((n : ℝ)+1) * t ≤ ε / 40 * t * t at h
    linarith only [h, mul_le_mul_of_nonneg_left hbig (abs_nonneg (g 0).re)]
  refine ⟨t / 2, (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr h2, ?_⟩
  intro z hz
  have hP : ∀ w ∈ Metric.sphere (0 : ℂ) ((2 : ℝ)^(n+2)),
      ‖∏' i, genusFactor (ρ i) w‖ ≤ Real.exp (ε / 640 * ((2 : ℝ)^(n+2))^2) := by
    intro w hw
    exact h3 w (by simpa only [Metric.mem_sphere, dist_zero_right] using
      (show dist w 0 ≤ (2 : ℝ)^(n+2) from (Metric.mem_sphere.mp hw).le))
  have hb := logarithm_circle_bound hd hp h0 hdg he (by positivity) (by positivity)
    (by positivity) (hQ n) hP (w := z) (by rw [hpow]; linarith only [hz])
  rw [hpow] at hb
  change (g z).re ≤ 3 * (A * ((n : ℝ)+1) * t + ε / 640 * (4 * t)^2) at hb
  rw [Complex.sub_re]
  linarith only [hb,hmain,abs_nonneg (g 0).re,neg_le_abs (g 0).re,
    mul_nonneg hε.le (sq_nonneg t)]

end FrontierPrime.Expanded
