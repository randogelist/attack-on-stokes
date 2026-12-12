import KTheta6N.Spine.KTHETA_WEIGHT5_REPRODUCIBLE_CLOSURE

/-!
An auxiliary transfer for the exact compact family.  The analytic energy
estimate remains the explicit hypothesis of this lemma.  The lemma proves
the epsilon bookkeeping and the conversion from K = 8n to the audited
RateUpper target.  It is not a proof of the energy estimate itself.
-/

namespace KTheta

open Filter

/-- The audited finite checker gives the integer upper-bound gate for
the frozen ten-mass vector. -/
theorem frozen_energy_grid_cap :
    100 * (Analytic.energyBoundAt Analytic.weights).hi <
      (-61 : ℤ) * Analytic.scale := by
  have hg : Analytic.energyGateAt Analytic.weights = true :=
    Analytic.frozen_energy_gate
  simp [Analytic.energyGateAt] at hg
  simpa only [neg_mul] using hg.2

theorem arch_rate_from_scaled_energy
    (hEnergy : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (rawValue n) ≤
        (-(6131 / 10000 : ℝ) + ε) * (8 * (n : ℝ)) ^ 2) :
    RateUpper (fun n => Real.log (rawValue n)) (-(976 / 25 : ℝ)) := by
  intro ε hε
  have hε64 : 0 < ε / 64 := by positivity
  filter_upwards [hEnergy (ε / 64) hε64] with n hn
  have hscale :
      (-(6131 / 10000 : ℝ) + ε / 64) * (8 * (n : ℝ)) ^ 2 =
        (-(24524 / 625 : ℝ) + ε) * (n : ℝ) ^ 2 := by ring
  rw [hscale] at hn
  have hconstants : (-(24524 / 625 : ℝ)) ≤ -(976 / 25 : ℝ) := by norm_num
  have hcoeff : (-(24524 / 625 : ℝ) + ε) ≤ -(976 / 25 : ℝ) + ε := by
    linarith
  exact hn.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (n : ℝ)))

end KTheta
