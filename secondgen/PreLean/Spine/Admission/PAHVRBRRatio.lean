import PreLean.Spine.Admission.PAHVRBRExact
import Mathlib.Analysis.Real.Sqrt

/-!
# Recovering a Dirichlet index from consecutive observations

If the leading binomial term has nonzero coefficient at index `m`,
the ratio of consecutive terms recovers the integer `m + 1`.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brRatio_and_rate {u : ℕ → ℂ} {m : ℕ} {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun N => u N / ((1 + point m : ℝ) : ℂ) ^ N) atTop (𝓝 c)) :
    (∀ᶠ N in atTop, u N ≠ 0) ∧
      Tendsto (fun N => u (N + 1) / u N) atTop (𝓝 ((1 + point m : ℝ) : ℂ)) ∧
      Tendsto (fun N => Real.sqrt ((‖u (N + 1) / u N‖ - 1)⁻¹))
        atTop (𝓝 (((m + 1 : ℕ) : ℝ))) ∧
      Tendsto (fun N => Real.log (1 + ‖u N‖) / (N : ℝ)) atTop (𝓝 (Real.log (1 + point m))) := by
  have hp : 0 < point m := by unfold point; positivity
  have ha : 1 < 1 + point m := lt_add_of_pos_right _ hp
  have hpos := zero_lt_one.trans ha
  let a := ((1 + point m : ℝ) : ℂ)
  have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm : ‖a‖ = 1 + point m := Complex.norm_of_nonneg hpos.le
  have hr : Tendsto (fun N => u (N + 1) / u N) atTop (𝓝 a) := by
    have h := ((ht.comp (tendsto_add_atTop_nat 1)).div ht hc).mul_const a
    rw [div_self hc, one_mul] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    change (u (N + 1) / a ^ (N + 1)) / (u N / a ^ N) * a = u (N + 1) / u N
    rw [div_div_div_comm, pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero N hne),
      div_mul_cancel₀ _ hne]
  refine ⟨?_, hr, ?_, ?_⟩
  · filter_upwards [ht.eventually_ne hc] with N hN
    intro hz
    exact hN (by rw [hz, zero_div])
  · have h := hr.norm.sub_const (1 : ℝ)
    rw [hnorm, add_sub_cancel_left] at h
    have hid : Real.sqrt ((point m)⁻¹) = ((m + 1 : ℕ) : ℝ) := by
      rw [point, one_div, inv_inv, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    rw [← hid]
    exact (h.inv₀ hp.ne').sqrt
  · apply log_rate_of_scaled_limit (u := fun N => ‖u N‖) ha (norm_pos_iff.mpr hc)
    simpa only [norm_div, norm_pow, Complex.norm_of_nonneg hpos.le] using ht.norm

end Secondgen.Admission
