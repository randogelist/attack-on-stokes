import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_01.MaximalCode_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_02.InteriorWeightLower_uncompiled
import Mathlib.Analysis.SpecificLimits.Normed

/-! AX05.3: new superlacunary comparison, using the parent's exact
cubic denominator, interior exponent, and actual weight lower bound.
All conclusions are ordinary theorems; no new research premise.
Initial source candidate; native elaboration pending. -/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

private theorem ax05_eventual_square_le_cubic :
    ∀ᶠ n : ℕ in atTop, n * n ≤ (3 : ℕ) ^ (n + 1) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^2 / (3 : ℝ)^n)
      atTop (nhds (0 : ℝ)) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^2 / (3 : ℝ)^n < 1 :=
    (tendsto_order.1 hlim).2 1 (by norm_num)
  filter_upwards [hsmall] with n hn
  have hnR : (n : ℝ)^2 ≤ (3 : ℝ)^n := by
    have hlt := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) n)).1 hn
    simpa only [one_mul] using hlt.le
  calc
    n * n = n^2 := by rw [pow_two]
    _ ≤ (3 : ℕ)^n := by exact_mod_cast hnR
    _ ≤ (3 : ℕ)^(n + 1) := by
      rw [pow_succ]
      omega

/-- Before the index shift, every fixed exponential is dominated by
the actual FRONTDOOR interior weight. -/
theorem ax05_weight_dominance
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) :
    Tendsto (fun n : ℕ =>
      (N : ℝ) ^ (2 * n) / (weight b σ n : ℝ)) atTop (nhds (0 : ℝ)) := by
  let η : ℝ := exponent σ
  have hη : 0 < η := exponent_pos σ hs.le ht
  have hb1 : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := (by norm_num : (0 : ℝ) < 1).trans hb1
  let a : ℝ := (b : ℝ) ^ (-η)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hbpos (-η)
  have ha1 : a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.mpr hη)
  have haLim : Tendsto (fun n : ℕ => a^n) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  have hscaled : Tendsto (fun n : ℕ => (N : ℝ)^2 * a^n)
      atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using haLim.const_mul ((N : ℝ)^2)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (N : ℝ)^2 * a^n < (1 / 2 : ℝ) :=
    (tendsto_order.1 hscaled).2 (1 / 2 : ℝ) (by norm_num)
  have hcompare : ∀ᶠ n : ℕ in atTop,
      (N : ℝ)^(2 * n) / (weight b σ n : ℝ) ≤ (1 / 2 : ℝ)^n := by
    filter_upwards [ax05_eventual_weight_lower b hb σ hs ht,
      ax05_eventual_square_le_cubic, hsmall] with n hw hsq hsm
    have hqpos : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
    have hp : (0 : ℝ) < (denom b n : ℝ)^η := Real.rpow_pos_of_pos hqpos η
    have hwpos : (0 : ℝ) < (weight b σ n : ℝ) := by
      exact_mod_cast ax05_weight_pos b hb σ n
    have hqlo : (b : ℝ) ^ (3 ^ (n + 1)) ≤ (denom b n : ℝ) := by
      rw [denom_cast]
      linarith
    have hqneg : (denom b n : ℝ)^(-η) ≤ a^(3^(n+1)) := by
      calc
        (denom b n : ℝ)^(-η) ≤ ((b : ℝ)^(3^(n+1)))^(-η) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hbpos _) hqlo (neg_nonpos.mpr hη.le)
        _ = a^(3^(n+1)) := (Real.rpow_pow_comm hbpos.le (-η) _).symm
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hNpow : (0 : ℝ) ≤ (N : ℝ)^(2*n) := pow_nonneg hN0 _
    calc
      (N : ℝ)^(2*n) / (weight b σ n : ℝ) ≤
          (N : ℝ)^(2*n) / (denom b n : ℝ)^η := by
        exact (div_le_div_iff₀ hwpos hp).2 (mul_le_mul_of_nonneg_left hw hNpow)
      _ = (N : ℝ)^(2*n) * (denom b n : ℝ)^(-η) := by
        rw [Real.rpow_neg hqpos.le η, div_eq_mul_inv]
      _ ≤ (N : ℝ)^(2*n) * a^(3^(n+1)) :=
        mul_le_mul_of_nonneg_left hqneg hNpow
      _ ≤ (N : ℝ)^(2*n) * a^(n*n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1.le hsq) hNpow
      _ = ((N : ℝ)^2 * a^n)^n := by
        rw [mul_pow, pow_mul (N : ℝ) 2 n, pow_mul a n n]
      _ ≤ (1 / 2 : ℝ)^n :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hN0 _) (pow_nonneg ha0.le n)) hsm.le n
  have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n)
      atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall (fun n =>
      lt_of_lt_of_le hl (div_nonneg (pow_nonneg (Nat.cast_nonneg N) _)
        (Nat.cast_nonneg _)))
  · intro u hu
    filter_upwards [hcompare, (tendsto_order.1 hgeom).2 u hu] with n hle hlt
    exact hle.trans_lt hlt

/-- Exact shifted domination required by AX05 and the AX06 tail receiver. -/
theorem ax05_shifted_weight_dominance
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) :
    Tendsto (fun j : ℕ =>
      (N : ℝ) ^ (2 * (j + 1)) / (weight b σ (j + 1) : ℝ))
      atTop (nhds (0 : ℝ)) :=
  (tendsto_add_atTop_iff_nat 1).2 (ax05_weight_dominance b hb σ hs ht N)

end NumberTheory.FrontdoorSpecialisation2
