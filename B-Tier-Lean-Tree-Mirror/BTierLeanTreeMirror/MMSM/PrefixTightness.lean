import BTierLeanTreeMirror.MMSM.Action
import BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# MMSM prefix-tightness bridge

This module converts the live projected-cutoff tightness endpoint into nullity
of the infinite-budget event.  It does not construct the required tightness
estimate: domination, escape, tightness, and the regular-to-selected null gap
remain explicit provider inputs.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- Probability that one projected observable exceeds a finite threshold. -/
noncomputable def cutoffTailMass {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (C : Nat → D → ℝ≥0∞) (M n : Nat) : ℝ :=
  μ.real {a | (M : ℝ≥0∞) < C n a}

/-- The compiler-facing form of the live `T3_PREFIX_TIGHTNESS` input.  Each
requested tolerance may choose its own threshold and arbitrarily late cutoffs. -/
def PrefixTightness {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (C : Nat → D → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, cutoffTailMass μ C M n < ε

/-- Finite-threshold lower and upper bounds for the cutoff limits. -/
theorem cutoffTailMass_bounds {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (K : D → ℝ≥0∞) (C : Nat → D → ℝ≥0∞)
    (hbelow : ∀ n a, C n a ≤ K a)
    (hescape : ∀ a, K a = ∞ → Tendsto (fun n => C n a) atTop (𝓝 ∞))
    (M : Nat) :
      μ.real {a | K a = ∞} ≤ liminf (cutoffTailMass μ C M) atTop ∧
        liminf (cutoffTailMass μ C M) atTop ≤
          limsup (cutoffTailMass μ C M) atTop ∧
        limsup (cutoffTailMass μ C M) atTop ≤
          μ.real {a | (M : ℝ≥0∞) < K a} := by
  have hu (n : Nat) :
      cutoffTailMass μ C M n ≤ μ.real {a | (M : ℝ≥0∞) < K a} :=
    measureReal_mono (fun a ha => ha.trans_le (hbelow n a))
  have upper := isBoundedUnder_of_eventually_le
    (f := atTop) (Eventually.of_forall hu)
  have lower := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall
      (fun n => (measureReal_nonneg : 0 ≤ cutoffTailMass μ C M n)))
  refine ⟨?_, liminf_le_limsup upper lower,
    limsup_le_of_le lower.isCoboundedUnder_le (Eventually.of_forall hu)⟩
  let A (N : Nat) : Set D := {a | ∀ n ≥ N, (M : ℝ≥0∞) < C n a}
  have hA : Monotone A := fun _ _ h _ ha n hn => ha n (h.trans hn)
  have hsub : {a | K a = ∞} ⊆ ⋃ N, A N := by
    intro a ha
    exact mem_iUnion.mpr (eventually_atTop.mp
      ((hescape a ha).eventually
        (eventually_gt_nhds (ENNReal.natCast_lt_top M))))
  have hlim :
      Tendsto (fun N => μ.real (A N)) atTop
        (𝓝 (μ.real (⋃ N, A N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (NativeImports.Nativizer05.MeasureWindow.tendsto_measure_iUnion_nat hA)
  apply (measureReal_mono hsub).trans
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  apply le_liminf_of_le upper.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop N] with n hn
  exact measureReal_mono (fun a ha => ha n hn)

/-- Prefix tightness forces the infinite-budget event to be null.  This is the
one direction needed by the fixed-law action route. -/
theorem infiniteBudget_null_of_prefixTightness
    {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (K : D → ℝ≥0∞) (C : Nat → D → ℝ≥0∞)
    (hbelow : ∀ n a, C n a ≤ K a)
    (hescape : ∀ a, K a = ∞ → Tendsto (fun n => C n a) atTop (𝓝 ∞))
    (htight : PrefixTightness μ C) :
    μ {a | K a = ∞} = 0 := by
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  obtain ⟨M, hM⟩ := htight _ (half_pos hpos)
  have hle := (cutoffTailMass_bounds μ K C hbelow hescape M).1.trans
    (liminf_le_of_frequently_le (hM.mono (fun _ h => h.le))
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall
          (fun n => (measureReal_nonneg : 0 ≤ cutoffTailMass μ C M n)))))
  exact (not_le_of_gt (half_lt_self hpos)) hle

/-- Feed one prefix-tightness provider for every outer cutoff family into the
existing action route.  The null regular-to-selected trace gap remains a
separate native provider obligation. -/
theorem coverage_of_prefixTightness
    {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (model : Model.{u,v} D)
    (B C : Nat → Nat → D → ℝ≥0∞)
    (hbreak : model.regularᶜ ⊆
      (⋃ m, {a | (⨆ n, B m n a) = ∞}))
    (hbelow : ∀ m n a, C m n a ≤ ⨆ j, B m j a)
    (hescape : ∀ m a, (⨆ j, B m j a) = ∞ →
      Tendsto (fun n => C m n a) atTop (𝓝 ∞))
    (htight : ∀ m, PrefixTightness μ (C m))
    (hlift : μ (model.regular \ model.admitted) = 0) :
    CoverageRoute μ model := by
  apply coverage_of_cutoffs μ model B hbreak ?_ hlift
  intro m
  exact infiniteBudget_null_of_prefixTightness μ
    (fun a => ⨆ n, B m n a) (C m)
    (hbelow m) (hescape m) (htight m)

end BTierLeanTreeMirror.MMSM
