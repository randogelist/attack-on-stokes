import BTierLeanTreeMirror.MMSM.Common
import BTierLeanTreeMirror.MMSM.FiniteTrace
import BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow

/-!
# MMSM finite-window endpoint

This module turns measurable finite certificate sections, full horizon mass,
and a null realization gap into full selected global mass.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v w

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

theorem admitted_antitone : Antitone W.admitted :=
  fun m n hmn =>
    NativeImports.Nativizer05.IndexedSetCore.range_subset_of_lift (W.trace n) (W.trace m) (W.shorten hmn)

/-- Exact selected realization at the trace-image boundary. -/
abbrev Realizes (M : Model.{u,w} D) : Prop :=
  M.admitted = W.allAdmitted

end Windows

variable {D : Type u} (W : Windows.{u,v} D)

/-- Compute all-window mass from measurable increasing finite sections. -/
theorem window_mass [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (c : Cost W) (hS : ∀ m k, MeasurableSet (finiteTraces W c m k)) :
    μ W.allAdmitted = ⨅ m, ⨆ k, μ (finiteTraces W c m k) := by
  have hm (m : Nat) : MeasurableSet (W.admitted m) := by
    rw [← finiteTraces_exhaust W c m]
    exact MeasurableSet.iUnion (hS m)
  have hmass (m : Nat) : μ (W.admitted m) = ⨆ k, μ (finiteTraces W c m k) := by
    rw [← finiteTraces_exhaust W c m]
    apply NativeImports.Nativizer05.MeasureWindow.measure_iUnion_monotone_nat
    intro i j hij a
    rintro ⟨x, hx, hk⟩
    exact ⟨x, hx, hk.trans hij⟩
  change μ (⋂ m, W.admitted m) = ⨅ m, ⨆ k, μ (finiteTraces W c m k)
  rw [NativeImports.Nativizer05.MeasureWindow.measure_iInter_antitone_nat (μ := μ) W.admitted_antitone
    (fun m => (hm m).nullMeasurableSet) ⟨0, NativeImports.Nativizer02.ProbabilityMass.measure_ne_top μ _⟩]
  simp_rw [hmass]

/-- Build coverage from finite sections and a null realization gap. -/
theorem coverage_of_sections [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{u,w} D)
    (c : Cost W)
    (hS : ∀ m k, MeasurableSet (finiteTraces W c m k))
    (hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1)
    (hgap : μ (W.allAdmitted \ M.admitted) = 0) :
    CoverageRoute μ M :=
  full_of_null_gap μ (by
    rw [window_mass W μ c hS]
    simp [hcover]) hgap

/-- Exact trace-image realization closes the window gap. -/
theorem coverage_of_realization [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{u,w} D)
    (c : Cost W)
    (hS : ∀ m k, MeasurableSet (finiteTraces W c m k))
    (hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1)
    (R : W.Realizes M) :
    CoverageRoute μ M := by
  apply coverage_of_sections W μ M c hS hcover
  rw [← R]
  simp

end BTierLeanTreeMirror.MMSM
