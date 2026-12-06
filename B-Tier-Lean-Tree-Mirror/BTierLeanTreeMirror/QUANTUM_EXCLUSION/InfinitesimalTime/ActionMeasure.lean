import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.AllDimensions
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Measure

/-!
# Action and measure receivers for infinitesimal QF time

This module makes the existing QUANTUM_EXCLUSION action and exceptional-measure
objects terminate in the canonical zero-germ set. The only analytical input is
the explicit `QFActionBridge`; no zero-defect estimate is constructed here.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v

/-- The physical bad set is exactly failure of positive-time strong evolution
under an explicit action bridge. -/
theorem badSet_eq_compl_positiveTimeStrongPreimage
    {D : Type u} {E : Type v} (B : QFActionBridge D E) :
    badSet B.action =
      (B.evolution ⁻¹' positiveTimeStrongSet B.provider)ᶜ := by
  unfold badSet
  rw [actionDomain_eq_positiveTimeStrongPreimage B]

/-- The same bad set is failure of infinitesimal-QF admission. -/
theorem badSet_eq_compl_infinitesimalQFPreimage
    {D : Type u} {E : Type v} (B : QFActionBridge D E) :
    badSet B.action =
      (B.evolution ⁻¹' infinitesimalQFSet B.provider)ᶜ := by
  unfold badSet
  rw [actionDomain_eq_infinitesimalQFPreimage B]

/-- The exceptional measure is the fixed law restricted to failure of
positive-time strong evolution. -/
theorem exclusionMeasure_eq_restrict_compl_positiveTimeStrongPreimage
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) (B : QFActionBridge D E) :
    exclusionMeasure μ B.action =
      μ.restrict ((B.evolution ⁻¹' positiveTimeStrongSet B.provider)ᶜ) := by
  unfold exclusionMeasure
  rw [badSet_eq_compl_positiveTimeStrongPreimage B]

/-- Zero action defect is exactly full mass of the infinitesimal-QF preimage. -/
theorem zeroDefect_iff_full_infinitesimalQFPreimage
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n)) :
    ZeroDefect μ B.action ↔
      μ (B.evolution ⁻¹' infinitesimalQFSet B.provider) = 1 := by
  simpa only [actionDomain_eq_infinitesimalQFPreimage B] using
    (zeroDefect_iff_full_regularityDomain μ B.action hfinite)

/-- Zero action defect is exactly full mass of the positive-time strong
preimage. -/
theorem zeroDefect_iff_full_positiveTimeStrongPreimage
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n)) :
    ZeroDefect μ B.action ↔
      μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1 := by
  simpa only [actionDomain_eq_positiveTimeStrongPreimage B] using
    (zeroDefect_iff_full_regularityDomain μ B.action hfinite)

/-- The zero exceptional measure criterion can be read directly as full mass
of positive-time strong evolution. -/
theorem exclusionMeasure_eq_zero_iff_full_positiveTimeStrongPreimage
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n)) :
    exclusionMeasure μ B.action = 0 ↔
      μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1 :=
  (exclusionMeasure_eq_zero_iff μ B.action).trans
    (zeroDefect_iff_full_positiveTimeStrongPreimage μ B hfinite)

/-- Named interconnection endpoint: all existing QUANTUM_EXCLUSION nullity
criteria terminate in the same infinitesimal-QF/positive-time-strong set. -/
theorem QUANTUM_EXCLUSION_AT_INFINITESIMAL_TIME
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n)) :
    (exclusionMeasure μ B.action = 0 ↔ ZeroDefect μ B.action) ∧
      (ZeroDefect μ B.action ↔
        μ (B.evolution ⁻¹' infinitesimalQFSet B.provider) = 1) ∧
      (ZeroDefect μ B.action ↔
        μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1) ∧
      (ZeroDefect μ B.action ↔
        ∀ n, μ {a | B.action n a = ∞} = 0) := by
  refine ⟨exclusionMeasure_eq_zero_iff μ B.action, ?_⟩
  refine ⟨zeroDefect_iff_full_infinitesimalQFPreimage μ B hfinite, ?_⟩
  exact ⟨zeroDefect_iff_full_positiveTimeStrongPreimage μ B hfinite,
    zeroDefect_iff_horizon_null μ B.action⟩

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
