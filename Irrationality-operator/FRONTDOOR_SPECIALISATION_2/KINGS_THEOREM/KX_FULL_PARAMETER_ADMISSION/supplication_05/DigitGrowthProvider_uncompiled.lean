import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_04.DigitGrowth_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_03.SuperlacunaryGrowth_uncompiled
import Mathlib.Tactic.Ring

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

open NumberTheory.Frontdoor Filter
open scoped Topology

/-- AX05 at the fixed interior exponent one supplies denominator growth
independently of the parameter of the digit family. The actual digits here
are the maximal digits at sigma=1. -/
theorem kx01_maximal_digit_growth_candidate : MaximalDigitGrowth := by
  intro b N hb hN ε hε
  have hExp : exponent (1 / 4 : ℝ) = 1 := by
    norm_num [exponent]
  have hgeo : ∀ᶠ j : ℕ in atTop,
      (N : ℝ)^(2*j) / (denom b j : ℝ) ≤ (1 / 2 : ℝ)^j := by
    simpa only [hExp, Real.rpow_one] using
      (ax05_denom_geometric_bound b hb (1 / 4) (by norm_num) (by norm_num) N)
  have hlim : Tendsto (fun j : ℕ => (N : ℝ)^2 * (1 / 2 : ℝ)^j)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          ((N : ℝ)^2)
  have hsmall : ∀ᶠ j : ℕ in atTop, (N : ℝ)^2 * (1 / 2 : ℝ)^j < ε :=
    (tendsto_order.1 hlim).2 ε hε
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hgeo.and hsmall)
  refine ⟨J, ?_⟩
  intro j hj
  obtain ⟨hgj, hsj⟩ := hJ j hj
  have hdigit := variableTerm_le_inv_denom b 1 (alphabet b 1)
    (kx01_maximal_admissible b hb) j
  calc
    variableTerm b (alphabet b 1) j * (N : ℝ)^(2*(j+1)) ≤
        (1 / (denom b j : ℝ)) * (N : ℝ)^(2*(j+1)) :=
      mul_le_mul_of_nonneg_right hdigit (by positivity)
    _ = (N : ℝ)^2 * ((N : ℝ)^(2*j) / (denom b j : ℝ)) := by
      rw [show 2*(j+1) = 2*j+2 by omega, pow_add]
      simp only [div_eq_mul_inv, one_mul]
      ring
    _ ≤ (N : ℝ)^2 * (1 / 2 : ℝ)^j :=
      mul_le_mul_of_nonneg_left hgj (by positivity)
    _ < ε := hsj

end NumberTheory.FrontdoorSpecialisation2.Kings
