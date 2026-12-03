import PriorityIdentities.FouriermanRestart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped ENNReal Interval

namespace Mejor.Fourierman

/-- Cost of a late time slice if its constructed restart remains within the front. -/
theorem fourierman_slice_budget_lower_of_restart_bound
    {C ν q remaining : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hq : 0 ≤ q) (hpos : 0 < remaining) (hshort : remaining < 1)
    (hbound : fouriermanRestartTime ν (fouriermanSliceSize C ν q) ≤ remaining) :
    ν ^ 3 / (128 * Real.pi ^ 3 * C ^ 2) * remaining⁻¹ ≤ q ^ 2 := by
  have hp : 0 < q := by
    rcases hq.eq_or_lt with he | hp
    · subst q
      simp [fouriermanSliceSize, fouriermanRestartTime] at hbound
      linarith
    · exact hp
  rw [fourierman_restart_time_eq hC hν hp] at hbound
  have hK : 0 < 128 * Real.pi ^ 3 * C ^ 2 := by positivity
  have hb := (div_le_iff₀ (mul_pos hK (sq_pos_of_pos hp))).mp hbound
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, div_le_iff₀ hK]
  calc
    ν ^ 3 ≤ remaining * (128 * Real.pi ^ 3 * C ^ 2 * q ^ 2) := hb
    _ = _ := by ring

/-- On each terminal dyadic window a physically contained restart forces a fixed
amount of Fourier budget, even if the budget is an infinite extended integral. -/
theorem fourierman_dyadic_budget_lower_of_restart_bound
    {C ν T r : ℝ} (hC : 0 < C) (hν : 0 < ν) (hr : 0 < r) (hshort : 2 * r < 1)
    (Q : ℝ → ℝ) (hQ : ∀ t ∈ Ioo (T - 2*r) (T - r), 0 ≤ Q t)
    (hbound : ∀ t ∈ Ioo (T - 2*r) (T - r),
      fouriermanRestartTime ν (fouriermanSliceSize C ν (Q t)) ≤ T - t) :
    ENNReal.ofReal (ν ^ 3 / (128 * Real.pi ^ 3 * C ^ 2) * Real.log 2) ≤
      ∫⁻ t in Ioo (T - 2*r) (T - r), ENNReal.ofReal ((Q t) ^ 2) := by
  let K := ν ^ 3 / (128 * Real.pi ^ 3 * C ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hab : T - 2*r ≤ T-r := by linarith
  have hcon : ContinuousOn (fun t : ℝ => K * (T-t)⁻¹) (Icc (T-2*r) (T-r)) := by
    refine continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.inv₀ ?_)
    intro t ht
    change T-t ≠ 0
    have := ht.2
    linarith
  have hi : IntegrableOn (fun t : ℝ => K * (T-t)⁻¹) (Ioo (T-2*r) (T-r)) :=
    hcon.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : (∫ t in Ioo (T-2*r) (T-r), K * (T-t)⁻¹) = K * Real.log 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹)]
    rw [show T - (T-r) = r by ring, show T - (T-2*r) = 2*r by ring,
      integral_inv_of_pos hr (by positivity), mul_div_cancel_right₀ _ hr.ne']
  change ENNReal.ofReal (K * Real.log 2) ≤ _
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply ENNReal.ofReal_le_ofReal
    apply fourierman_slice_budget_lower_of_restart_bound hC hν (hQ t ht) _ _ (hbound t ht)
    · linarith [ht.2]
    · linarith [ht.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hK (inv_nonneg.mpr (by linarith [ht.2]))

end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_dyadic_budget_lower_of_restart_bound
