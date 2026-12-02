import ModifiedNSE.Euclidean
import ModifiedNSE.Integrated

/-! The Euclidean time-integrated Fourier criterion for the same physical
solution and Friedrichs family as the compact-window criterion. -/

set_option autoImplicit false

namespace ModifiedNSE.Euclidean
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {d : ℕ} {ν : ℝ} {a : Datum d}

/-- On any subset of nonnegative times the charge of a fixed Euclidean
cutoff is measurable. For a.e. fixed frequency its coefficient is continuous
in time. Fatou's lemma then makes the frequency integral lower semicontinuous
even without uniform continuity in the frequency variable. -/
theorem FriedrichsFamily.cutoffCharge_measurable_subtype (g : FriedrichsFamily ν a)
    (N : ℕ) (s : Set ℝ) (hs : s ⊆ Ici 0) :
    Measurable (fun t : s => cutoffCharge g N t.val) := by
  let weight : Space d → ℝ≥0∞ := fun ξ => ENNReal.ofReal (‖ξ‖ ^ (d - 1))
  let squareNorm : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ 2)
  let density (t : s) (ξ : Space d) : ℝ≥0∞ :=
    weight ξ * ∑ i : Fin d, squareNorm (g.coeff N t.val ξ i)
  have hw : Continuous weight := ENNReal.continuous_ofReal.comp (continuous_norm.pow _)
  have hsq : Continuous squareNorm := ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
  have hm (t : s) : AEMeasurable (density t) volume := by
    have hsum : AEMeasurable (fun ξ : Space d =>
        ∑ i : Fin d, squareNorm (g.coeff N t.val ξ i)) volume :=
      Finset.aemeasurable_fun_sum Finset.univ (fun i _ =>
        hsq.measurable.comp_aemeasurable (g.finite N t.val (hs t.property) i).aestronglyMeasurable.aemeasurable)
    exact hw.measurable.aemeasurable.mul hsum
  have hc : ∀ᵐ ξ : Space d, Continuous (fun t : s => density t ξ) := by
    filter_upwards [g.support N, g.equation N] with ξ hsupport heq
    have component (i : Fin d) : Continuous (fun t : s => g.coeff N t.val ξ i) := by
      by_cases hinside : ‖ξ‖ ≤ (N : ℝ)
      · have hcTime : ContinuousOn (fun t : ℝ => g.coeff N t ξ i) s := by
          intro t ht
          exact (heq hinside t (hs ht) i).continuousWithinAt.mono hs
        exact hcTime.domRestrict
      · have hz : (fun t : s => g.coeff N t.val ξ i) = (fun _ : s => (0 : ℂ)) := by
          funext t
          exact hsupport (lt_of_not_ge hinside) t.val (hs t.property) i
        rw [hz]
        exact continuous_const
    have hcSum : Continuous (fun t : s =>
        ∑ i : Fin d, squareNorm (g.coeff N t.val ξ i)) :=
      continuous_finsetSum Finset.univ (fun i _ => hsq.comp (component i))
    exact (ENNReal.continuous_const_mul (a := weight ξ) ENNReal.ofReal_ne_top).comp hcSum
  have hsc : LowerSemicontinuous (fun t : s => ∫⁻ ξ : Space d, density t ξ) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro t
    refine le_trans ?_ (lintegral_liminf_le' (u := 𝓝 t) (f := density) hm)
    apply lintegral_mono_ae
    filter_upwards [hc] with ξ hξ
    exact ((hξ.tendsto t).liminf_eq).symm.le
  change Measurable (fun t : s =>
    ENNReal.ofReal (inverseVolumeFactor d) * ∫⁻ ξ : Space d, density t ξ)
  exact measurable_const.mul hsc.measurable

theorem FriedrichsFamily.cutoffSquare_aemeasurable (g : FriedrichsFamily ν a)
    (N : ℕ) (T : ℝ) :
    AEMeasurable (fun t => (cutoffCharge g N t) ^ 2) (volume.restrict (Ico 0 T)) := by
  have hm : AEMeasurable (cutoffCharge g N) (volume.restrict (Ico 0 T)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ico
      (g.cutoffCharge_measurable_subtype N (Ico 0 T) (fun _ ht => ht.1))
  exact hm.pow_const (2 : ℕ)

/-- The cutoff limit of the squared-charge time integrals on a finite window. -/
def budgetLimit (g : FriedrichsFamily ν a) (H : ℝ) : ℝ≥0∞ :=
  Integrated.budgetLimit (cutoffCharge g) H

def FiniteAction (g : FriedrichsFamily ν a) : Prop :=
  ∀ n : ℕ, budgetLimit g ((n : ℝ) + 1) < ⊤

theorem Estimates.terminal_action {g : FriedrichsFamily ν a}
    {u : Velocity d} {τ : ℝ≥0∞} (e : Estimates g u τ) :
    τ < ⊤ → (∫⁻ t in Ico (0 : ℝ) τ.toReal, (fieldCharge (u t)) ^ 2) = ⊤ := by
  obtain ⟨C, hC, hs⟩ := e.sobolev
  exact Integrated.terminal_of_serrin hC hs e.serrin

theorem budgetLimit_lt_top_iff_before {u : Velocity d} {p : Pressure d}
    {τ : ℝ≥0∞} (flow : Evolution ν a u p τ) (g : FriedrichsFamily ν a)
    (e : Estimates g u τ) (H : ℝ) (hH : 0 ≤ H) :
    budgetLimit g H < ⊤ ↔ ENNReal.ofReal H < τ :=
  Integrated.budgetLimit_lt_top_iff_before (e.comparison flow)
    (fun N => g.cutoffSquare_aemeasurable N τ.toReal) e.terminal_action H hH

theorem regular_iff_finiteAction {u : Velocity d} {p : Pressure d}
    {τ : ℝ≥0∞} (front : MaximalFront ν a u p τ) (g : FriedrichsFamily ν a)
    (e : Estimates g u τ) : Regular ν a ↔ FiniteAction g :=
  (regular_iff_top front).trans
    (Integrated.finite_iff_global (e.comparison front.toEvolution)
      (fun N => g.cutoffSquare_aemeasurable N τ.toReal) e.terminal_action).symm

theorem finiteAction_iff_fourierFinite (hν : 0 < ν)
    {u : Velocity d} {p : Pressure d} {τ : ℝ≥0∞}
    (front : MaximalFront ν a u p τ) (g : FriedrichsFamily ν a)
    (e : Estimates g u τ) : FiniteAction g ↔ FourierFinite g :=
  (regular_iff_finiteAction front g e).symm.trans
    (regular_iff_fourierFinite_of_estimates hν front g e)

end
end ModifiedNSE.Euclidean
