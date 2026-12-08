import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.subspine.DominationBridge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_02.InteriorWeightLower_uncompiled
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! AX05.3: discharge the geometric denominator sub-axiom separately.
The concrete cubic denominator and the parent's interior exponent are
the only project-specific analytic inputs to this comparison.
Native elaboration remains pending. -/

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

/-- Quantitative comparison for the actual cubic denominator.
It does not depend on weights, maximal digit sums, or the AX05 conclusion. -/
theorem ax05_denom_geometric_bound
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (N : ℝ) ^ (2 * n) / (denom b n : ℝ) ^ exponent σ ≤
        (1 / 2 : ℝ) ^ n := by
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
  filter_upwards [ax05_eventual_square_le_cubic, hsmall] with n hsq hsm
  have hqpos : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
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
  change (N : ℝ)^(2*n) / (denom b n : ℝ)^η ≤ (1 / 2 : ℝ)^n
  calc
    (N : ℝ)^(2*n) / (denom b n : ℝ)^η =
        (N : ℝ)^(2*n) * (denom b n : ℝ)^(-η) := by
      rw [Real.rpow_neg hqpos.le η, div_eq_mul_inv]
    _ ≤ (N : ℝ)^(2*n) * a^(3^(n+1)) :=
      mul_le_mul_of_nonneg_left hqneg hNpow
    _ ≤ (N : ℝ)^(2*n) * a^(n*n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1.le hsq) hNpow
    _ = ((N : ℝ)^2 * a^n)^n := by
      rw [mul_pow, pow_mul (N : ℝ) 2 n, pow_mul a n n]
    _ ≤ (1 / 2 : ℝ)^n :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hN0 _) (pow_nonneg ha0.le n)) hsm.le n

/-- The second explicit sub-axiom, now with a complete proof candidate. -/
theorem ax05_subax_denom_geometric_native :
    AX05_SUBAX_DENOM_GEOMETRIC_BOUND := by
  intro b σ hb hs ht N _hN
  exact ax05_denom_geometric_bound b hb σ hs ht N

/-- Preserve the original stronger helper with unrestricted N. -/
theorem ax05_weight_dominance
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) :
    Tendsto (fun n : ℕ =>
      (N : ℝ) ^ (2 * n) / (weight b σ n : ℝ)) atTop (nhds (0 : ℝ)) :=
  ax05_weight_dominance_of_eventual_bounds b σ hb N
    (ax05_eventual_weight_lower b hb σ hs ht)
    (ax05_denom_geometric_bound b hb σ hs ht N)

/-- Original shifted helper; statement unchanged. -/
theorem ax05_shifted_weight_dominance
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) :
    Tendsto (fun j : ℕ =>
      (N : ℝ) ^ (2 * (j + 1)) / (weight b σ (j + 1) : ℝ))
      atTop (nhds (0 : ℝ)) :=
  (tendsto_add_atTop_iff_nat 1).2 (ax05_weight_dominance b hb σ hs ht N)

end NumberTheory.FrontdoorSpecialisation2
