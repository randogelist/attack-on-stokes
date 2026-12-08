import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! B03.7; N13. Geometric decay and reverse triangle inequality.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators Topology

namespace NumberTheory.FrontdoorSpecialisation2

open Filter

/-- The same leading coefficient gives the eventual exact lower bound.
No positivity assumption on relationBound is needed. -/
theorem ax03_eventualLowerBound (g : DirichletLIndex →₀ ℂ) (N : ℕ)
    (hN : 1 ≤ N) (hne : relationCoefficient g N ≠ 0)
    (hrem : ∀ r : ℕ,
      ‖(N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N‖ ≤
        relationBound g * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 * r)) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ‖relationCoefficient g N‖ / (2 * (N : ℝ) ^ (2 * r)) ≤
        ‖relationShift g r‖ := by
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
  have hlim : Tendsto (fun r : ℕ => relationBound g * ρ ^ (2 * r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (pow_nonneg hρ0 2) hρsq).const_mul (relationBound g)
    simpa only [pow_mul, mul_zero] using h
  have ha : 0 < ‖relationCoefficient g N‖ := norm_pos_iff.mpr hne
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (half_pos ha))
  refine ⟨R, ?_⟩
  intro r hr
  have hsmall : relationBound g * ρ ^ (2 * r) <
      ‖relationCoefficient g N‖ / 2 := hR r hr
  have herr :
      ‖(N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N‖ ≤
        relationBound g * ρ ^ (2 * r) := hrem r
  have htri : ‖relationCoefficient g N‖ ≤
      (N : ℝ) ^ (2 * r) * ‖relationShift g r‖ +
      ‖(N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N‖ := by
    calc
      ‖relationCoefficient g N‖ =
          ‖(N : ℂ) ^ (2 * r) * relationShift g r -
            ((N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N)‖ := by
        rw [sub_sub_cancel]
      _ ≤ _ := by
        simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
          norm_sub_le ((N : ℂ) ^ (2 * r) * relationShift g r)
            ((N : ℂ) ^ (2 * r) * relationShift g r - relationCoefficient g N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hden : 0 < 2 * (N : ℝ) ^ (2 * r) := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith only [hsmall, herr, htri]

end NumberTheory.FrontdoorSpecialisation2
