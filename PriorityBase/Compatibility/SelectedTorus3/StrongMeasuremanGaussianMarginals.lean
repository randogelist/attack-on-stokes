import StrongMeasuremanAction
import StrongMeasuremanCylinderMass
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure

/-! # Finite Gaussian marginals for the original-trace torus endpoint

The draw is a product of standard normals. The synthesis `datum` includes the
Fourier covariance weights. A finite marginal uses that same synthesis with
the omitted input coordinates set to zero.
-/

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal

namespace StrongMeasureman

/-- Measurability of the projected-horizon action follows from the original
field evaluations and the finite Fourier formula for the upper limit. -/
theorem measurable_prefixBudgetAction {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x)) (n : ℕ) :
    Measurable (prefixBudgetAction ν hν n ∘ datum) := by
  apply measurable_torusAction ν hν datum heval
  unfold prefixWindow
  apply Measurable.div_const
  apply Measurable.pow_const
  unfold prefixEnergy coefficientEnergy
  exact Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
    Complex.continuous_normSq.measurable.comp (measurable_datumFourierCoeff datum heval k i)

namespace GaussianMarginals

variable {ι : Type*}

/-- Extend retained real inputs to a full sample before applying the same synthesis. -/
noncomputable def zeroExtend (J : Finset ι) (x : J → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : i ∈ J then x ⟨i, h⟩ else 0

theorem measurable_zeroExtend (J : Finset ι) : Measurable (zeroExtend J) := by
  classical
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ J
  · simpa only [zeroExtend, dif_pos h] using (measurable_pi_apply (⟨i, h⟩ : J) :
      Measurable (fun x : J → ℝ => x ⟨i, h⟩))
  · simpa only [zeroExtend, dif_neg h] using (measurable_const : Measurable (fun _ : J → ℝ => (0 : ℝ)))

variable (ν : ℝ) (hν : 0 < ν) (datum : (ι → ℝ) → SmoothDatum)

/-- A finite product-law tail evaluated on the native Galerkin path and its
projected QFB horizon. -/
noncomputable def marginalTail (J : Finset ι) (n M : ℕ) : ℝ :=
  (Measure.pi (fun _ : J => gaussianReal 0 1)).real
    {x | (M : ℝ≥0∞) < prefixBudgetAction ν hν n (datum (zeroExtend J x))}

variable (J : ℕ → Finset ι)

local notation "γ" => Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

/-- The retained inputs recover every physical coefficient in the spherical
Galerkin state, almost surely under the fixed law. -/
def RetainsCutoff : Prop :=
  ∀ n, ∀ᵐ ω ∂γ, ∀ k ∈ cutoffModes (n + 1),
    datumFourierCoeff (datum ω).val k =
      datumFourierCoeff (datum (zeroExtend (J n) ((J n).restrict ω))).val k

theorem prefixTail_eq_finiteGaussian
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x))
    (hretain : RetainsCutoff datum J) (n M : ℕ) :
    cutoffTailMass γ (fun j => prefixBudgetAction ν hν j ∘ datum) M n =
      marginalTail ν hν datum (J n) n M := by
  have he := measurable_prefixBudgetAction ν hν (datum ∘ zeroExtend (J n))
    (fun x => (heval x).comp (measurable_zeroExtend (J n))) n
  have hm := torus_prefix_tail_eq_marginal γ ν hν datum n M (J n).restrict
    (datum ∘ zeroExtend (J n)) (measurable_restrict _).aemeasurable
    (measurableSet_lt measurable_const he) (hretain n)
  simpa only [Measure.infinitePi_map_restrict, marginalTail, Function.comp_apply] using hm

/-- The finite Gaussian test supplies precisely the tightness premise on the
physical actions at the original datum's own QFB time. -/
theorem tight_iff_finiteGaussian
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x))
    (hretain : RetainsCutoff datum J) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong γ (fun n => torusBudgetAction ν hν n ∘ datum) φ) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, marginalTail ν hν datum (J n) n M < ε := by
  have hB := measurable_torusBudgetAction ν hν datum heval
  rw [← torus_regular_ae_iff_tight_subsequence γ ν hν datum hB,
    torus_regular_ae_iff_frequently_small_prefix γ ν hν datum hB]
  simp only [prefixTail_eq_finiteGaussian ν hν datum J heval hretain]

/-- SM-T09 on the sampling space, with the budget obligation expressed entirely
in finite Gaussian marginals and the gap measured at the original trace. -/
theorem admission_iff_finiteGaussian_and_null_gap {G : Type*} (trace : G → SmoothDatum)
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x))
    (hretain : RetainsCutoff datum J)
    (hsound : ∀ g, Regular3 ν (trace g).val)
    (htrace : NullMeasurableSet (torusTraceEvent trace datum) γ) :
    γ (torusTraceEvent trace datum) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, marginalTail ν hν datum (J n) n M < ε) ∧
        γ ({ω | Regular3 ν (datum ω).val} \ torusTraceEvent trace datum) = 0 := by
  rw [torus_admission_iff_tight_and_null_gap γ ν hν datum trace hsound
    (measurable_torusBudgetAction ν hν datum heval) htrace,
    tight_iff_finiteGaussian ν hν datum J heval hretain]

/-- On the law of the synthesized smooth field, admission is membership in the
range of the selected global trace. Both its mass and its regular gap are
transported with that same synthesis, allowing completed-measurable ranges. -/
theorem field_admission_iff_finiteGaussian_and_null_gap {G : Type*} (trace : G → SmoothDatum)
    (hdatum : Measurable datum) (hretain : RetainsCutoff datum J)
    (hsound : ∀ g, Regular3 ν (trace g).val)
    (hrange : NullMeasurableSet (range trace) (Measure.map datum γ)) :
    Measure.map datum γ (range trace) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, marginalTail ν hν datum (J n) n M < ε) ∧
        Measure.map datum γ ({a : SmoothDatum | Regular3 ν a.val} \ range trace) = 0 := by
  have hreg := measurableSet_regularTorus ν hν id (measurable_smoothDatum_apply id measurable_id)
  have hgap : NullMeasurableSet ({a : SmoothDatum | Regular3 ν a.val} \ range trace) (Measure.map datum γ) :=
    hreg.nullMeasurableSet.diff hrange
  have htrace : NullMeasurableSet (torusTraceEvent trace datum) γ :=
    hrange.preimage ⟨hdatum, Measure.AbsolutelyContinuous.rfl⟩
  rw [Measure.map_apply₀ hdatum.aemeasurable hrange, Measure.map_apply₀ hdatum.aemeasurable hgap]
  exact admission_iff_finiteGaussian_and_null_gap ν hν datum J trace
    (measurable_smoothDatum_apply datum hdatum) hretain hsound htrace

#print axioms prefixTail_eq_finiteGaussian
#print axioms tight_iff_finiteGaussian
#print axioms admission_iff_finiteGaussian_and_null_gap

#print axioms field_admission_iff_finiteGaussian_and_null_gap

end GaussianMarginals
end StrongMeasureman
