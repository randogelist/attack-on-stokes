import BTierLeanTreeMirror.QUANTUM_EXCLUSION.MMSMBridge

/-!
# QUANTUM_EXCLUSION: finite-observation majorant

The finite-horizon bad event has one explicit upper bound at each finite
observation budget. Bounds which have infimum zero force nullity of that
horizon event, hence zero defect and (with the separately supplied exact
physical identification and representation gap) MMSM.

This module supplies only the logical receiver. It does NOT construct the
Gaussian observations, prove their upper bounds, or establish their
vanishing. All these estimates remain explicit hypotheses.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION

universe u v

/-- A fixed-law numerical upper bound for each horizon and observation budget.
The bound may depend on the viscosity through the supplied action profile. -/
abbrev ObservationBound := Nat → Nat → ℝ≥0∞

/-- The probability of infinite physical action at horizon n is bounded by
every finite observation level N. This is the missing analytical estimate. -/
def ObservationalSoundness {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) (U : ObservationBound) : Prop :=
  ∀ n N, μ {a | A n a = ∞} ≤ U n N

/-- Vanishing of finite-observation upper bounds at each *fixed* horizon.
No exchange of the horizon and observation limits is assumed. -/
def ObservationVanishing (U : ObservationBound) : Prop :=
  ∀ n, (⨅ N, U n N) = 0

/-- A single finite horizon is null if its probability is below every
observation bound and the infimum of those bounds is zero. -/
theorem horizon_null_of_observations {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) (U : ObservationBound)
    (hbound : ObservationalSoundness μ A U)
    (hvanish : ObservationVanishing U) (n : Nat) :
    μ {a | A n a = ∞} = 0 := by
  apply le_antisymm _ bot_le
  calc
    μ {a | A n a = ∞} ≤ ⨅ N, U n N := le_iInf (fun N => hbound n N)
    _ = 0 := hvanish n

/-- Exact receiver: per-horizon finite-observation bounds with zero infimum
exclude the physical exceptional set in measure. They do not prove that the
hypotheses hold for any native Navier–Stokes Gaussian. -/
theorem zeroDefect_of_observations {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) (U : ObservationBound)
    (hbound : ObservationalSoundness μ A U)
    (hvanish : ObservationVanishing U) :
    ZeroDefect μ A := by
  exact (zeroDefect_iff_horizon_null μ A).2
    (fun n => horizon_null_of_observations μ A U hbound hvanish n)

/-- An observation provider and the separate selected-representation gap give
the pre-existing MMSM cell coverage route. -/
theorem coverage_of_observations {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (M : MMSM.Model.{u,v} D) (A : ActionProfile D)
    (U : ObservationBound)
    (hidentify : regularityDomain A = M.regular)
    (hbound : ObservationalSoundness μ A U)
    (hvanish : ObservationVanishing U)
    (hgap : μ (M.regular \ M.admitted) = 0) :
    MMSM.CoverageRoute μ M :=
  coverage_of_quantum_exclusion μ M A hidentify
    (zeroDefect_of_observations μ A U hbound hvanish) hgap

end BTierLeanTreeMirror.QUANTUM_EXCLUSION

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- All-dimensional receiver: the fixed law is indexed only by the
dimension/domain case; observational bounds are permitted to depend on
viscosity. The Gaussian estimates and the selected representation gap
remain independent external inputs. -/
theorem MMSM_of_observation_bounds
    (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
    (μ : ∀ i, Measure (D i))
    (M : ∀ i, RealViscosity → Model.{u,v} (D i))
    (A : ∀ i, RealViscosity → QUANTUM_EXCLUSION.ActionProfile (D i))
    (U : ∀ i, RealViscosity → QUANTUM_EXCLUSION.ObservationBound)
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hidentify : ∀ i ν,
      QUANTUM_EXCLUSION.regularityDomain (A i ν) = (M i ν).regular)
    (hbound : ∀ i ν,
      QUANTUM_EXCLUSION.ObservationalSoundness (μ i) (A i ν) (U i ν))
    (hvanish : ∀ i ν,
      QUANTUM_EXCLUSION.ObservationVanishing (U i ν))
    (hgap : ∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) :
    MMSM D μ M :=
  MMSM_of_routes D μ M native hA (fun i ν =>
    QUANTUM_EXCLUSION.coverage_of_observations
      (μ i) (M i ν) (A i ν) (U i ν)
      (hidentify i ν) (hbound i ν) (hvanish i ν) (hgap i ν))

end BTierLeanTreeMirror.MMSM
