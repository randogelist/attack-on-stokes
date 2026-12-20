import AttackOnTPC.RHTPC.Spine.AnalyticInputs
import AttackOnTPC.RHTPC.Spine.Divisors
import AttackOnTPC.RHTPC.Spine.SampledEnergy
import AttackOnTPC.RHTPC.Spine.Sieve

/-!
# Arbitrarily sparse twin starts suffice

At a twin start the sieve gives an upper bound for B. After the finite
sample comparison the resulting loss is smaller than every fixed power.
The only analytic proof argument here is MellinGrowth.
-/

set_option autoImplicit false

open Filter

namespace AttackOnTPC.RHTPC

theorem logEnergy_le (X : ℕ) :
    logEnergy X ≤ 2 * B X + 2 * sampleConstant^2 * (X : ℝ)^3 := by
  refine (sample_error logSignal sampleConstant sampleConstant_nonneg sample_approx X).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (negativeEnergy_le X) (by norm_num)) le_rfl

theorem logEnergy_at_twins (cx : CX_RH_TPC_MIXED_SIEVE) :
    ∀ᶠ X : ℕ in atTop, TwinAt X →
      logEnergy X ≤ (X : ℝ)^4 * (4 + 8 * H ((X+2)^2)^3 + 2 * sampleConstant^2) := by
  filter_upwards [cx_twin_upper cx, eventually_ge_atTop (2 : ℕ)] with X hb h2
  intro ht
  have hx2 : (2 : ℝ) ≤ X := by exact_mod_cast h2
  have hx : (1 : ℝ) ≤ X := by linarith only [hx2]
  have hH := pow_nonneg (divisor_H_nonneg ((X+2)^2)) 3
  have hr : |R X| ≤ (2 * (X : ℝ)) * H ((X+2)^2)^3 :=
    (abs_R_le X).trans (mul_le_mul_of_nonneg_right (by linarith only [hx2]) hH)
  have hr3 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (X : ℝ)^3 by positivity)
  have hx34 : (X : ℝ)^3 ≤ (X : ℝ)^4 := pow_le_pow_right₀ hx (by decide)
  have hK := mul_le_mul_of_nonneg_left hx34 (sq_nonneg sampleConstant)
  linarith only [logEnergy_le X, hb ht, hr3, hK]

private theorem energy_factor_small (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      4 + 8 * H ((X+2)^2)^3 + 2 * sampleConstant^2 < (X : ℝ)^δ := by
  have hs := (isLittleO_log_rpow_rpow_atTop 3 hd).bound
    (by norm_num : 0 < (1 : ℝ) / 2000)
  have hg := (tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (10 + 4 * sampleConstant^2))
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hs.and (hg.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hx h2
  obtain ⟨hb, hp, hl⟩ := hY (X : ℝ) (hN.le.trans (Nat.cast_le.mpr hx))
  change 10 + 4 * sampleConstant^2 ≤ (X : ℝ)^δ at hp
  change 1 ≤ Real.log (X : ℝ) at hl
  have hl0 : 0 ≤ Real.log (X : ℝ) := zero_le_one.trans hl
  change ‖Real.log (X : ℝ) ^ (3 : ℝ)‖ ≤ 1 / 2000 * ‖(X : ℝ)^δ‖ at hb
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl0 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) δ)] at hb
  have hm : H ((X+2)^2) ≤ 5 * Real.log (X : ℝ) := by
    rw [H_eq]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_two]
    have hlog := Real.log_le_log (show (0 : ℝ) < ((X+2 : ℕ) : ℝ) by positivity)
      (show ((X+2 : ℕ) : ℝ) ≤ (X : ℝ)^2 by
        exact_mod_cast (show X+2 ≤ X^2 by nlinarith))
    rw [Real.log_pow, Nat.cast_two] at hlog
    linarith only [hlog, hl]
  have hc := pow_le_pow_left₀ (divisor_H_nonneg _) hm 3
  linarith only [hb, hp, hc]

theorem logEnergy_subpower_at_twins (cx : CX_RH_TPC_MIXED_SIEVE)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, TwinAt X → logEnergy X < (X : ℝ)^((4 : ℝ) + δ) := by
  filter_upwards [logEnergy_at_twins cx, energy_factor_small δ hd,
    eventually_ge_atTop (1 : ℕ)] with X hb hf h1
  intro ht
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr h1
  rw [Real.rpow_add hx, Real.rpow_ofNat]
  exact (hb ht).trans_lt (mul_lt_mul_of_pos_left hf (pow_pos hx 4))

theorem rh_of_tpc (hg : MellinGrowth) (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : AttackOnTPC.TwinPrimeConjecture) : _root_.RiemannHypothesis := by
  by_contra hf
  obtain ⟨δ, hd, hl⟩ := hg hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.and (logEnergy_subpower_at_twins cx δ hd))
  obtain ⟨p, hp, hpair⟩ := ht N
  obtain ⟨hlower, hupper⟩ := hN p hp
  exact (hupper hpair).not_ge hlower

end AttackOnTPC.RHTPC
