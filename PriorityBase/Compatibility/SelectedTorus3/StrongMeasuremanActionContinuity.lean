import StrongMeasuremanDatum
import XRegular.GalerkinFlowContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of each cutoff action on a variable forward slab, and the
closed finite budget sections of the original periodic smooth data. -/

open Set MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped ENNReal NNReal Topology

namespace StrongMeasureman

/-- A nonnegative density continuous for forward time has a continuous
slab integral up to any nonnegative continuous horizon. -/
theorem continuous_lintegral_Icc_varying_horizon {P : Type*} [TopologicalSpace P]
    (f : P → ℝ → ℝ) (hf : Continuous (fun q : P × ℝ≥0 => f q.1 q.2))
    (hf0 : ∀ a t, 0 ≤ t → 0 ≤ f a t) (H : P → ℝ) (hH : Continuous H)
    (hH0 : ∀ a, 0 ≤ H a) :
    Continuous (fun a => ∫⁻ t in Icc (0 : ℝ) (H a), ENNReal.ofReal (f a t)) := by
  let F : P → ℝ → ℝ := fun a t => f a t.toNNReal
  have hc : Continuous F.uncurry :=
    hf.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hi : Continuous (fun a => ∫ t in (0 : ℝ)..H a, F a t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hH
  refine (ENNReal.continuous_ofReal.comp hi).congr ?_
  intro a
  change ENNReal.ofReal (∫ t in (0 : ℝ)..H a, F a t) = _
  rw [intervalIntegral.integral_of_le (hH0 a), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hc.uncurry_left a).integrableOn_Icc
      (Filter.Eventually.of_forall fun t => hf0 a t.toNNReal t.toNNReal.coe_nonneg)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [F, Real.coe_toNNReal t ht.1]

/-- The canonical cutoff action varies continuously with the sampled datum
and any continuous nonnegative horizon. -/
theorem continuous_torusAction {P : Type*} [TopologicalSpace P] (ν : ℝ) (hν : 0 < ν)
    (a : P → SmoothDatum) (ha : Continuous (fun q : P × Vec => (a q.1).val q.2))
    (H : P → ℝ) (hH : Continuous H) (hH0 : ∀ p, 0 ≤ H p) (n : ℕ) :
    Continuous (fun p => action (torusDensity ν hν (a p)) (H p) n) :=
  continuous_lintegral_Icc_varying_horizon
    (fun p t => canonicalD ν hν (a p) n t ^ 2 / ν ^ 3)
    (continuous_torusDensityReal_nonneg ν hν a ha n)
    (fun _ _ _ => div_nonneg (sq_nonneg _) (pow_nonneg hν.le _)) H hH hH0

/-- Continuity at the data-dependent QFB horizon. -/
theorem continuous_torusBudgetAction {P : Type*} [TopologicalSpace P] (ν : ℝ) (hν : 0 < ν)
    (a : P → SmoothDatum) (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) (n : ℕ) :
    Continuous (torusBudgetAction ν hν n ∘ a) :=
  continuous_torusAction ν hν a ha (fun p => torusQFBWindow ν (a p))
    (continuous_torusQFBWindow ν a ha)
    (fun p => QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative (a p).val) hν) n

/-- The supremum over all actual Galerkin cutoff actions is lower semicontinuous. -/
theorem lowerSemicontinuous_torusBudget {P : Type*} [TopologicalSpace P] (ν : ℝ) (hν : 0 < ν)
    (a : P → SmoothDatum) (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) :
    LowerSemicontinuous (fun p => ⨆ n, torusBudgetAction ν hν n (a p)) := by
  intro p threshold hp
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hp
  have above : ∀ᶠ q in 𝓝 p, threshold < torusBudgetAction ν hν n (a q) :=
    (continuous_torusBudgetAction ν hν a ha n).continuousAt (Ioi_mem_nhds hn)
  exact above.mono fun q hq => hq.trans_le (le_iSup (fun k => torusBudgetAction ν hν k (a q)) n)

theorem continuous_periodicCodeBudgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Continuous (torusBudgetAction ν hν n ∘ periodicCodeDatum) :=
  continuous_torusBudgetAction ν hν periodicCodeDatum continuous_periodicCodeDatum_joint n

theorem lowerSemicontinuous_periodicCodeBudget (ν : ℝ) (hν : 0 < ν) :
    LowerSemicontinuous (fun z => ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) :=
  lowerSemicontinuous_torusBudget ν hν periodicCodeDatum continuous_periodicCodeDatum_joint

theorem isClosed_periodicCodeBudgetSection (ν : ℝ) (hν : 0 < ν) (M : ℕ) :
    IsClosed (budgetSection (fun z => ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) M) := by
  have sections : budgetSection (fun z => ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) M =
      ⋂ n, {z | torusBudgetAction ν hν n (periodicCodeDatum z) ≤ (M : ℝ≥0∞)} :=
    Set.ext fun z => by
      rw [mem_iInter]
      change (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) ≤ (M : ℝ≥0∞) ↔
        ∀ n, torusBudgetAction ν hν n (periodicCodeDatum z) ≤ (M : ℝ≥0∞)
      exact iSup_le_iff
  rw [sections]
  exact isClosed_iInter fun n => isClosed_le (continuous_periodicCodeBudgetAction ν hν n) continuous_const

#print axioms continuous_periodicCodeBudgetAction
#print axioms lowerSemicontinuous_periodicCodeBudget
#print axioms isClosed_periodicCodeBudgetSection

end StrongMeasureman
