import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.supplication_02.RelativeBand_uncompiled
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

open Filter
open scoped Topology

/-- The factor-three band follows from AX03's quantitative geometric
remainder and the two triangle inequalities, with no new number theory. -/
theorem kx02_relative_band_extraction_candidate : RelativeBandExtraction := by
  intro hLeading g hg
  obtain ⟨N, hN, hne, _hmin, hrem, _hLower⟩ := hLeading g hg
  let ρ : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_iff₀ (by positivity)).2
    simp only [one_mul]
    exact_mod_cast (show N < N + 1 by omega)
  have hρsq : ρ ^ 2 < 1 := by
    calc
      ρ ^ 2 = ρ * ρ := by ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ1.le hρ0
      _ < 1 := by simpa using hρ1
  have hlim : Tendsto (fun r : ℕ => relationBound g * ρ ^ (2*r))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (pow_nonneg hρ0 2) hρsq).const_mul (relationBound g)
    simpa only [pow_mul, mul_zero] using h
  have ha : 0 < ‖relationCoefficient g N‖ := norm_pos_iff.mpr hne
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (half_pos ha))
  refine ⟨N, hN, ‖relationCoefficient g N‖ / 2, half_pos ha, J, ?_⟩
  intro r hr
  let z : ℂ := (N : ℂ)^(2*r) * relationShift g r
  let a : ℂ := relationCoefficient g N
  have herr : ‖z - a‖ ≤ relationBound g * ρ^(2*r) := hrem r
  have hsmall : relationBound g * ρ^(2*r) < ‖a‖ / 2 := hJ r hr
  have hl : ‖a‖ ≤ ‖z‖ + ‖z-a‖ := by
    calc
      ‖a‖ = ‖z - (z - a)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hu : ‖z‖ ≤ ‖z-a‖ + ‖a‖ := by
    calc
      ‖z‖ = ‖(z-a)+a‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hz : ‖z‖ = (N : ℝ)^(2*r) * ‖relationShift g r‖ := by
    simp only [z, norm_mul, norm_pow, Complex.norm_natCast]
  rw [hz] at hl hu
  change ‖a‖ / 2 ≤ _ ∧ _ ≤ 3 * (‖a‖ / 2)
  constructor <;> linarith only [herr, hsmall, hl, hu]

end NumberTheory.FrontdoorSpecialisation2.Kings
