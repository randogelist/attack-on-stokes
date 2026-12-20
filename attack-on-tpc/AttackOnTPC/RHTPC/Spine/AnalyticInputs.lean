import AttackOnTPC.RHTPC.Spine.LogSignal
import AttackOnTPC.RHTPC.Spine.MeanError

/-!
These properties specify the analytic lemmas still requiring Lean proofs.
None takes the mixed sieve hypothesis as an argument. Neither of the
two zeta estimates mentions the sieve, a twin start, or the rank predictor.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

def logEnergy (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, (max 0 (-logSignal n))^2

/-- Sufficient positive margin from the integrated explicit formula. -/
def RHMargin : Prop :=
  _root_.RiemannHypothesis → ∀ K : ℝ, 0 < K →
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ≤ logSignal n

/-- Uniform in the cutoff after fixing the exponent. A limsup does not suffice. -/
def MellinGrowth : Prop :=
  ¬ _root_.RiemannHypothesis → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ ((4 : ℝ) + δ) ≤ logEnergy X

/-- Only the gap above 1 is needed from the singular series calculation. -/
def MobiusMain : Prop :=
  ∃ L : ℝ, 1 < L ∧ Tendsto mainCoeff atTop (nhds L)

/-- A list of open formal obligations. There is no global instance of this type. -/
structure AnalyticEstimates : Prop where
  margin : RHMargin
  growth : MellinGrowth
  coefficient : MobiusMain
  progressions : MeanAP

end AttackOnTPC.RHTPC
