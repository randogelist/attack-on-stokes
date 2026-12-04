import BTierLeanTreeMirror.MMSM.Window
import BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuity

/-!
# N04.3 alternate receiver for the finite-window mass endpoint

The live window_mass statement is unchanged. This receiver uses only the
Nat-indexed measurable-family continuity lemmas prepared by Nativizer04
and their Nativizer02 support, instead of either upstream general measure
continuity theorem or the Nativizer05 measure-window implementation.
The existing live caller is preserved. No compiler result is asserted.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v
variable {D : Type u} (W : Windows.{u,v} D)

/-- Alternative proof of the exact MMSM window_mass statement. -/
theorem window_mass_native04 [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (c : Cost W) (hS : ∀ m k, MeasurableSet (finiteTraces W c m k)) :
    μ W.allAdmitted = ⨅ m, ⨆ k, μ (finiteTraces W c m k) := by
  have hm (m : Nat) : MeasurableSet (W.admitted m) := by
    rw [← finiteTraces_exhaust W c m]
    exact NativeImports.Nativizer04.MeasurableSetCore.iUnion_nat (hS m)
  have hmass (m : Nat) : μ (W.admitted m) = ⨆ k, μ (finiteTraces W c m k) := by
    rw [← finiteTraces_exhaust W c m]
    apply NativeImports.Nativizer04.WindowContinuity.measure_iUnion_nat
    · intro i j hij a
      rintro ⟨x, hx, hk⟩
      exact ⟨x, hx, hk.trans hij⟩
    · exact hS m
  change μ (⋂ m, W.admitted m) = ⨅ m, ⨆ k, μ (finiteTraces W c m k)
  rw [NativeImports.Nativizer04.WindowContinuity.measure_iInter_nat (μ := μ) W.admitted_antitone hm]
  simp_rw [hmass]

end BTierLeanTreeMirror.MMSM
