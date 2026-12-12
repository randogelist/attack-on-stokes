import KTheta6N.Spine.CHAIN_ZETA_5_IRRAT_CUSTOM_PHASE2

/-!
The two analytic assumptions in the audited chain depend on `M` and `I`
only through the scalar energy `(3/4)*M-I`.  The configuration bound is
monotone in this scalar, so the cap can be saturated without loss.

This is a proof candidate; it has not been compiled locally.  It does not
prove the fixed configuration bound, the other inputs, or irrationality.
-/

open scoped BigOperators

namespace KTheta.Phase3.Arch

noncomputable section

/-- Largest energy compatible with the audited strong real cap. -/
def capEnergy : ℝ := -(6131/10000 : ℝ) - KTheta.Stage3.Arch.scaleConstant

/-- A canonical parameter pair attaining the cap energy. -/
theorem canonical_energy :
    KTheta.CustomChain.Arch.energyTerm 0 (-capEnergy) = capEnergy := by
  unfold KTheta.CustomChain.Arch.energyTerm
  ring

theorem canonical_cap :
    KTheta.CustomChain.Arch.FrozenPotentialCap 0 (-capEnergy) := by
  unfold KTheta.CustomChain.Arch.FrozenPotentialCap
  rw [canonical_energy]
  unfold capEnergy
  linarith

/-- Weakening the exponent in the pointwise majorant preserves the bound.
The positivity hypotheses on `y` ensure all envelope factors are nonnegative.
-/
theorem configuration_mono (M I M' I' : ℝ)
    (he : KTheta.CustomChain.Arch.energyTerm M I ≤
      KTheta.CustomChain.Arch.energyTerm M' I')
    (hconfig : KTheta.CustomChain.Arch.FrozenConfigurationBound M I) :
    KTheta.CustomChain.Arch.FrozenConfigurationBound M' I' := by
  intro n hn y hy hinj
  have henv : 0 ≤ ∏ i : Fin (6*n), KTheta.Stage3.Arch.envelope n (y i) := by
    apply Finset.prod_nonneg
    intro i hi
    unfold KTheta.Stage3.Arch.envelope
    have hyi := hy i
    positivity
  have hm := mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))
  have harg :
      36*(n:ℝ)^2*Real.log (8*(n:ℝ)) +
        64*(KTheta.CustomChain.Arch.energyTerm M I)*(n:ℝ)^2 +
        84*(n:ℝ)*Real.log (8*(n:ℝ)) + 100*(n:ℝ) ≤
      36*(n:ℝ)^2*Real.log (8*(n:ℝ)) +
        64*(KTheta.CustomChain.Arch.energyTerm M' I')*(n:ℝ)^2 +
        84*(n:ℝ)*Real.log (8*(n:ℝ)) + 100*(n:ℝ) := by
    nlinarith
  exact (hconfig n hn y hy hinj).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) henv)

/-- The two analytic premises are jointly feasible exactly when the
single configuration estimate at the cap energy holds.  This is an
equivalence of assumptions, not a proof that either side holds. -/
theorem analytic_inputs_iff_canonical_configuration :
    (∃ M I : ℝ, KTheta.CustomChain.Arch.FrozenPotentialCap M I ∧
      KTheta.CustomChain.Arch.FrozenConfigurationBound M I) ↔
      KTheta.CustomChain.Arch.FrozenConfigurationBound 0 (-capEnergy) := by
  constructor
  · rintro ⟨M, I, hcap, hconfig⟩
    have he : KTheta.CustomChain.Arch.energyTerm M I ≤
        KTheta.CustomChain.Arch.energyTerm 0 (-capEnergy) := by
      rw [canonical_energy]
      unfold KTheta.CustomChain.Arch.FrozenPotentialCap at hcap
      unfold capEnergy
      linarith
    exact configuration_mono M I 0 (-capEnergy) he hconfig
  · intro hconfig
    exact ⟨0, -capEnergy, canonical_cap, hconfig⟩

/-- Existing audited conditional chain with its two analytic parameters
fixed at the maximal energy allowed by the cap.  The configuration bound
and all arithmetic and high-profile assumptions remain explicit. -/
theorem irrational_of_canonical_configuration
    (hsmall : KTheta.CustomSmall.FrozenSmallCoefficientBound)
    (hmiddle : KTheta.CustomChain.MiddleCoefficients)
    (hhigh : KTheta.CustomChain.HighCoefficients)
    (htail : KTheta.CustomChain.TailCoefficients)
    (hconfig : KTheta.CustomChain.Arch.FrozenConfigurationBound 0 (-capEnergy))
    (hmiddleRate : KTheta.RateLower KTheta.CustomPrimeSum.middle
      (-(86421/50000 : ℝ)))
    (C : ℝ) (hC : 0 ≤ C)
    (hc : KTheta.Phase2.Rates.HighProfileComparison C) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  KTheta.Phase2.Rates.irrational_of_high_profile_comparison
    hsmall hmiddle hhigh htail 0 (-capEnergy) canonical_cap hconfig
    hmiddleRate C hC hc

end
end KTheta.Phase3.Arch
