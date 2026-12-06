import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.ActionMeasure
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Observation

/-!
# Observation bounds at infinitesimal QF time

Per-horizon finite-observation bounds already imply zero action defect. This
module redirects that conclusion to the canonical infinitesimal-QF and
positive-time strong sets and then to MMSM coverage.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v w

/-- Vanishing observation bounds force full mass of the infinitesimal-QF
preimage. -/
theorem full_infinitesimalQFPreimage_of_observations
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E) (U : ObservationBound)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n))
    (hbound : ObservationalSoundness μ B.action U)
    (hvanish : ObservationVanishing U) :
    μ (B.evolution ⁻¹' infinitesimalQFSet B.provider) = 1 :=
  (zeroDefect_iff_full_infinitesimalQFPreimage μ B hfinite).1
    (zeroDefect_of_observations μ B.action U hbound hvanish)

/-- Vanishing observation bounds force full mass of the positive-time strong
preimage. -/
theorem full_positiveTimeStrongPreimage_of_observations
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (B : QFActionBridge D E) (U : ObservationBound)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n))
    (hbound : ObservationalSoundness μ B.action U)
    (hvanish : ObservationVanishing U) :
    μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1 :=
  (zeroDefect_iff_full_positiveTimeStrongPreimage μ B hfinite).1
    (zeroDefect_of_observations μ B.action U hbound hvanish)

/-- Observation bounds also annihilate the restricted exceptional measure. -/
theorem exclusionMeasure_eq_zero_of_observations
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) (B : QFActionBridge D E) (U : ObservationBound)
    (hbound : ObservationalSoundness μ B.action U)
    (hvanish : ObservationVanishing U) :
    exclusionMeasure μ B.action = 0 :=
  (exclusionMeasure_eq_zero_iff μ B.action).2
    (zeroDefect_of_observations μ B.action U hbound hvanish)

/-- Observation bounds plus the selected-representation gap give MMSM coverage,
with the physical regular set identified directly as the positive-time strong
preimage. -/
theorem coverage_of_positiveTimeStrong_observations
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (M : MMSM.Model.{u,w} D)
    (B : QFActionBridge D E) (U : ObservationBound)
    (hregular :
      B.evolution ⁻¹' positiveTimeStrongSet B.provider = M.regular)
    (hbound : ObservationalSoundness μ B.action U)
    (hvanish : ObservationVanishing U)
    (hgap : μ (M.regular \ M.admitted) = 0) :
    MMSM.CoverageRoute μ M :=
  coverage_of_observations μ M B.action U
    ((actionDomain_eq_positiveTimeStrongPreimage B).trans hregular)
    hbound hvanish hgap

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
