import StrongMeasuremanTorus
import XRegular.GalerkinMeasurableData
import XRegular.GalerkinFlowMeasurability
import Mathlib.MeasureTheory.Measure.Prod

/-! # Measurability of the native spherical Galerkin actions on the three-torus

The cutoff radius is `n + 1`. Its initial coefficients and its QFB waiting time
are both computed from the same sampled physical field. Only nonnegative times
enter the integral, where the Galerkin ODE controls the coefficient path. -/

open Set MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped ENNReal NNReal

namespace StrongMeasureman

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_forwardDensity (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (heval : ∀ x, Measurable (fun ω => (datum ω).val x)) (n : ℕ) :
    Measurable (fun p : Ω × ℝ≥0 => torusDensity ν hν (datum p.1) n p.2) := by
  let g := fun ω => canonicalFamily ν hν (datum ω) n
  have hi := measurable_restrictFiniteState_initial ν hν datum heval n
  have hs := measurable_galerkinState hν.le g hi
  have hD : Measurable (fun p : Ω × ℝ≥0 => canonicalD ν hν (datum p.1) n p.2) := by
    unfold canonicalD coefficientDissipation
    refine Finset.measurable_fun_sum _ (fun k hk => Finset.measurable_fun_sum _ (fun i _ => ?_))
    have hc := (measurable_pi_apply i).comp ((measurable_pi_apply (⟨k, hk⟩ : ↥(cutoffModes (n + 1)))).comp hs)
    exact measurable_const.mul (Complex.continuous_normSq.measurable.comp hc)
  exact ((hD.pow_const 2).div_const _).ennreal_ofReal

private theorem measurable_windowIntegral (q : Ω → ℝ → ℝ≥0∞)
    (hq : Measurable (fun p : Ω × ℝ≥0 => q p.1 p.2)) (H : Ω → ℝ) (hH : Measurable H) :
    Measurable (fun ω => ∫⁻ t in Icc (0 : ℝ) (H ω), q ω t) := by
  classical
  let D := fun p : Ω × ℝ => q p.1 (p.2.toNNReal : ℝ)
  let W := {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 ≤ H p.1}
  have hD : Measurable D := hq.comp
    (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hW : MeasurableSet W := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hH.comp measurable_fst))
  have heq : (fun ω => ∫⁻ t : ℝ, W.indicator D (ω, t)) =
      (fun ω => ∫⁻ t in Icc (0 : ℝ) (H ω), q ω t) := by
    funext ω
    calc
      _ = ∫⁻ t : ℝ, (Icc 0 (H ω)).indicator (fun t => D (ω, t)) t := by
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ Icc 0 (H ω)
        · exact (Set.indicator_of_mem (show (ω, t) ∈ W from ht) D).trans
            (Set.indicator_of_mem ht (fun t => D (ω, t))).symm
        · exact (Set.indicator_of_notMem (show (ω, t) ∉ W from ht) D).trans
            (Set.indicator_of_notMem ht (fun t => D (ω, t))).symm
      _ = ∫⁻ t in Icc 0 (H ω), D (ω, t) := lintegral_indicator measurableSet_Icc _
      _ = _ := setLIntegral_congr_fun measurableSet_Icc (fun t ht => by
        simp only [D, Real.coe_toNNReal t ht.1])
  exact (congrArg Measurable heq).mp ((hD.indicator hW).lintegral_prod_right' (ν := volume))

/-- Spherical Galerkin action at any measurable horizon, including horizons
which depend on the sampled datum. -/
theorem measurable_torusAction (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (heval : ∀ x, Measurable (fun ω => (datum ω).val x))
    (H : Ω → ℝ) (hH : Measurable H) (n : ℕ) :
    Measurable (fun ω => action (torusDensity ν hν (datum ω)) (H ω) n) :=
  measurable_windowIntegral (fun ω => torusDensity ν hν (datum ω) n)
    (measurable_forwardDensity ν hν datum heval n) H hH

/-- The measurability premise of `torus_admission_iff_tight_and_null_gap`
for the original smooth field sampled by any law with measurable evaluations. -/
theorem measurable_torusBudgetAction (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (heval : ∀ x, Measurable (fun ω => (datum ω).val x)) :
    ∀ n, Measurable (torusBudgetAction ν hν n ∘ datum) :=
  fun n => measurable_torusAction ν hν datum heval _ (measurable_torusQFBWindow ν datum heval) n

/-- The native action on smooth data with their evaluation σ-algebra. -/
theorem measurable_nativeBudgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n) :=
  measurable_torusBudgetAction ν hν id (measurable_smoothDatum_apply id measurable_id) n

/-- The native action criterion makes ordinary global regularity a measurable event. -/
theorem measurableSet_regularTorus (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x)) :
    MeasurableSet {ω | Regular3 ν (datum ω).val} := by
  have heq : {ω | Regular3 ν (datum ω).val} =
      {ω | (⨆ n, torusBudgetAction ν hν n (datum ω)) < ⊤} :=
    Set.ext (fun ω => T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (datum ω))
  rw [heq]
  exact measurableSet_lt (Measurable.iSup (measurable_torusBudgetAction ν hν datum heval))
    measurable_const

/-- Any choice of the native maximal lifetime is measurable. Only existence of
a front certifying the chosen lifetime is used; its choice need not be measurable. -/
theorem measurable_maximalLifetime (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (heval : ∀ x, Measurable (fun ω => (datum ω).val x)) (τ : Ω → ℝ≥0∞)
    (hfront : ∀ ω, ∃ u p, MaximalClassicalFront ν (datum ω).val u p (τ ω)) :
    Measurable τ := by
  refine measurable_of_Ioi (fun r => ?_)
  by_cases hr : r = ⊤
  · simp [hr]
  have heq : τ ⁻¹' Ioi r =
      {ω | (⨆ n, action (torusDensity ν hν (datum ω)) r.toReal n) < ⊤} := by
    ext ω
    obtain ⟨u, p, F⟩ := hfront ω
    have H := T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν (datum ω) u p (τ ω) F
      r.toReal ENNReal.toReal_nonneg
    simpa only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, ENNReal.ofReal_toReal hr]
      using H.symm
  rw [heq]
  exact measurableSet_lt (Measurable.iSup
    (measurable_torusAction ν hν datum heval (fun _ => r.toReal) measurable_const)) measurable_const

#print axioms measurable_torusBudgetAction
#print axioms measurable_maximalLifetime

end StrongMeasureman
