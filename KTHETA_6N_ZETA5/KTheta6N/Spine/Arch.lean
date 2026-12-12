import KTheta6N.Spine.KThetaStage3Arch

/-!
# Frozen KTheta analytic interface (candidate; not executed)

This module translates the two *still unproved* analytic hypotheses into
the existing exact raw-value rate. It introduces no axioms and no proof
holes. In particular, the exact global real potential bound and the actual
pointwise configuration bound remain premises of the final declaration.
The definitions use exactly the (M,I) normalization and the constants
C=84, D=100 from the paper argument. The imported Stage 3 sources have not
been externally compiled/audited in the present session.
-/

open scoped BigOperators

namespace KTheta.CustomChain.Arch

noncomputable section

/-- The dual-energy term, with total comparison-measure mass `3/4`. -/
def energyTerm (M I : ℝ) : ℝ := (3/4:ℝ) * M - I

/-- The strong real cap claimed by the rational interval paper replay.
This is a proposition to be proved, not the Boolean grid certificate. -/
def FrozenPotentialCap (M I : ℝ) : Prop :=
  KTheta.Stage3.Arch.scaleConstant + energyTerm M I ≤ -(6131/10000:ℝ)

/-- The exact pointwise integrand estimate to be obtained by the
configuration/logarithmic-energy argument. The constants 84 and 100 are
fixed here; the proposition is not assumed as an axiom. -/
def FrozenConfigurationBound (M I : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : Fin (6*n) → ℝ,
    (∀ i, 0 < y i) → Function.Injective y →
    KTheta.Stage3.Arch.configuration n y ≤
      Real.exp (36*(n:ℝ)^2*Real.log (8*(n:ℝ)) +
        64*(energyTerm M I)*(n:ℝ)^2 +
        84*(n:ℝ)*Real.log (8*(n:ℝ)) + 100*(n:ℝ)) *
      ∏ i, KTheta.Stage3.Arch.envelope n (y i)

/-- An explicit tail bound used to confine all perturbed maxima to a
fixed compact interval. This is a real inequality only; its connection
to the actual frozen potential remains a separate obligation. -/
theorem elementary_tail_linear {t : ℝ} (ht : 1 ≤ t) :
    -(2 * Real.pi * t) + (9/4:ℝ) * Real.log t +
        5 / (512 * t^2) + t ≤
      -(11/4:ℝ) * t - 9/4 + 5/512 := by
  have ht0 : 0 < t := by linarith
  have hsq : (1:ℝ) ≤ t^2 := by nlinarith
  have hden : 0 < 512*t^2 := by positivity
  have hdiv : (5:ℝ) / (512*t^2) ≤ 5/512 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos ht0
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hp : 0 ≤ (Real.pi-3)*t := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The explicit tail upper bound is below `-18` from `t = 6` onward. -/
theorem elementary_tail_below_six {t : ℝ} (ht : 6 ≤ t) :
    -(2 * Real.pi * t) + (9/4:ℝ) * Real.log t +
        5 / (512 * t^2) + t < -18 := by
  have h := elementary_tail_linear (show (1:ℝ) ≤ t by linarith)
  linarith

/-- The strong rational cap implies the weaker cap required by the imported
analytic rate theorem. This is real arithmetic and introduces no numerical
certificate assumption other than the explicitly named `hcap`. -/
theorem cap_for_arch (M I : ℝ) (hcap : FrozenPotentialCap M I) :
    KTheta.Stage3.Arch.scaleConstant + energyTerm M I ≤ -(61/100:ℝ) := by
  unfold FrozenPotentialCap at hcap
  linarith

/-- The actual `rawValue` obtains the frozen archimedean rate from the
real cap and pointwise configuration estimate. Both premises remain visible
in the theorem signature and must be proved in separate modules. -/
theorem rawRate_from_frozen_bounds (M I : ℝ)
    (hcap : FrozenPotentialCap M I)
    (hconfig : FrozenConfigurationBound M I) :
    KTheta.RateUpper (fun n => Real.log (KTheta.rawValue n)) (-(976/25:ℝ)) := by
  apply KTheta.Stage3.Arch.arch_of_configuration_bound (energyTerm M I) 84 100
  · exact cap_for_arch M I hcap
  · exact hconfig

end
end KTheta.CustomChain.Arch
