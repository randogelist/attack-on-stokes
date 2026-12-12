import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimeRestriction
import KTheta6N.Spine.PNTA_Consequences

/-!
# Relative density of the primes congruent to one

The arithmetic progression PNT supplies a log-weighted sum. For any
subset of the primes up to X, the cost of replacing log p by log X is
bounded by the cost over all primes. The ordinary PNT makes that cost
o(X), so the same normalization works for every fixed progression.

The two inputs below are `chebyshev_asymptotic_pnt` and `pi_alt'` in
KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Consequences.lean at
randogelist/attack-on-stokes revision 5c374f0cac8a62ddf8e0c0c2b3d916f217d6af7b.
-/

noncomputable section
namespace BKQ
open Filter Asymptotics
open scoped BigOperators Topology

private def primesOneMod (M X : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => M ∣ p - 1)

/-- Using the representative 1 % M also covers M = 1. -/
private theorem progression_log_sum (M X : ℕ) :
    (∑ p ∈ (Finset.Iic X).filter Nat.Prime,
      if p % M = 1 % M then Real.log p else 0) =
    ∑ p ∈ primesOneMod M X, Real.log p := by
  have he : (Finset.Iic X).filter Nat.Prime = Nat.primesLE X := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesLE]
  rw [he, primesOneMod, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : p % M = 1 % M ↔ M ∣ p - 1 := by
    rw [eq_comm]
    exact Nat.modEq_iff_dvd' (Nat.one_lt_of_mem_primesLE hp).le
  simp only [h]

private theorem progression_log_limit (M : ℕ) (hm : 0 < M) :
    Tendsto (fun X => (∑ p ∈ primesOneMod M X, Real.log p) / (X : ℝ))
      atTop (𝓝 (1 / (M.totient : ℝ))) := by
  have hc : Nat.Coprime (1 % M) M := by
    by_cases h : M = 1
    · simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < M)]
      simp
  have hφ : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  have hn : ∀ᶠ x : ℝ in atTop, x / (M.totient : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_ne_zero hx.ne' hφ
  have hp := chebyshev_asymptotic_pnt hm hc (Nat.mod_lt 1 hm)
  have hlim := ((isEquivalent_iff_tendsto_one hn).mp hp).comp tendsto_natCast_atTop_atTop
  apply (hlim.div_const (M.totient : ℝ)).congr'
  filter_upwards with X
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast, progression_log_sum]
  rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hφ]

theorem all_prime_count_limit :
    Tendsto (fun X : ℕ => ((Nat.primesLE X).card : ℝ) * Real.log X / (X : ℝ))
      atTop (𝓝 1) := by
  have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (Real.log_pos hx).ne'
  have hlim := (isEquivalent_iff_tendsto_one hn).mp pi_alt'
  apply (hlim.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards with X
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast,
    Nat.primesLE_card_eq_primeCounting, div_div_eq_mul_div]

private def logLoss (X : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (Real.log X - Real.log p)

private theorem logLoss_eq (X : ℕ) (S : Finset ℕ) :
    logLoss X S = (S.card : ℝ) * Real.log X - ∑ p ∈ S, Real.log p := by
  rw [logLoss, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

private theorem progression_loss_limit (M : ℕ) :
    Tendsto (fun X => logLoss X (primesOneMod M X) / (X : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE X, Real.log p) / (X : ℝ))
      atTop (𝓝 1) := by
    simpa [primesOneMod] using progression_log_limit 1 Nat.one_pos
  have hall : Tendsto (fun X => logLoss X (Nat.primesLE X) / (X : ℝ)) atTop (𝓝 0) := by
    simpa only [logLoss_eq, sub_div, sub_self] using all_prime_count_limit.sub ht
  have hpos : ∀ X p : ℕ, p ∈ Nat.primesLE X → 0 ≤ Real.log X - Real.log p := by
    intro X p hp
    apply sub_nonneg.mpr
    exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
      (by exact_mod_cast Nat.le_of_mem_primesLE hp)
  refine squeeze_zero ?_ ?_ hall
  · intro X
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    unfold logLoss primesOneMod
    exact Finset.sum_nonneg fun p hp => hpos X p (Finset.mem_filter.mp hp).1
  · intro X
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold logLoss primesOneMod
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => hpos X p hp)

/-- The exact density is the reciprocal of Euler's totient. -/
theorem fixedProgressionDensity : FixedProgressionDensity := by
  intro M hm
  have hφ : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  refine ⟨1 / (M.totient : ℝ), one_div_pos.mpr hφ, ?_⟩
  have hnum : Tendsto (fun X => ((primesOneMod M X).card : ℝ) * Real.log X / (X : ℝ))
      atTop (𝓝 (1 / (M.totient : ℝ))) := by
    simpa only [logLoss_eq, sub_div, sub_add_cancel, zero_add] using
      (progression_loss_limit M).add (progression_log_limit M hm)
  have hlim := hnum.div all_prime_count_limit one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hw : primeWindow 0 X = Nat.primesLE X := by
    ext p
    simp [primeWindow, Nat.primesLE_eq_filter_range]
  rw [Pi.div_apply, div_div_div_cancel_right₀ (zero_lt_one.trans hx).ne',
    mul_div_mul_right _ _ (Real.log_pos hx).ne', hw, primesOneMod]

end BKQ
end
