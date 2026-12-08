import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.subspine.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_01.MaximalCode_uncompiled
import Frontdoor.DenominatorEdge
import Mathlib.Analysis.SpecificLimits.Basic

/-! The two sub-axioms compose by positive-denominator comparison,
a geometric squeeze, and the exact cofinal shift j+1.
No import of the original uncompiled growth proof. -/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

theorem ax05_domination_of_subaxioms
    (hWeight : AX05_SUBAX_INTERIOR_WEIGHT_LOWER)
    (hDenom : AX05_SUBAX_DENOM_GEOMETRIC_BOUND)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun j : ℕ =>
      (N : ℝ) ^ (2 * (j + 1)) / (weight b σ (j + 1) : ℝ))
      atTop (nhds (0 : ℝ)) := by
  have hcompare : ∀ᶠ n : ℕ in atTop,
      (N : ℝ) ^ (2 * n) / (weight b σ n : ℝ) ≤
        (1 / 2 : ℝ) ^ n := by
    filter_upwards [hWeight b σ hb hs ht, hDenom b σ hb hs ht N hN] with n hw hd
    have hq : (0 : ℝ) < (denom b n : ℝ) ^ exponent σ :=
      Real.rpow_pos_of_pos (denom_cast_positive b n) _
    have hwpos : (0 : ℝ) < (weight b σ n : ℝ) := by
      exact_mod_cast ax05_weight_pos b hb σ n
    have hnum : 0 ≤ (N : ℝ) ^ (2 * n) :=
      pow_nonneg (Nat.cast_nonneg N) _
    calc
      (N : ℝ) ^ (2 * n) / (weight b σ n : ℝ) ≤
          (N : ℝ) ^ (2 * n) / (denom b n : ℝ) ^ exponent σ :=
        (div_le_div_iff₀ hwpos hq).2 (mul_le_mul_of_nonneg_left hw hnum)
      _ ≤ (1 / 2 : ℝ) ^ n := hd
  have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ =>
      (N : ℝ) ^ (2 * n) / (weight b σ n : ℝ)) atTop (nhds (0 : ℝ)) := by
    apply tendsto_order.2
    constructor
    · intro l hl
      exact Eventually.of_forall (fun n =>
        lt_of_lt_of_le hl (div_nonneg (pow_nonneg (Nat.cast_nonneg N) _)
          (Nat.cast_nonneg _)))
    · intro u hu
      filter_upwards [hcompare, (tendsto_order.1 hgeom).2 u hu] with n hle hlt
      exact hle.trans_lt hlt
  exact (tendsto_add_atTop_iff_nat 1).2 hlim

end NumberTheory.FrontdoorSpecialisation2
