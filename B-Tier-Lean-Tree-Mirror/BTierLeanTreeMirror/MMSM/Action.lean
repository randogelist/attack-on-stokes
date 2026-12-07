import BTierLeanTreeMirror.MMSM.Common
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore

/-!
# MMSM fixed-law action endpoint

This module converts cutoff-event nullity, physical soundness, and a null
regular-to-selected trace gap into full selected mass under one fixed law.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- Convert cutoff-event nullity into full selected mass. -/
theorem coverage_of_cutoffs {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{u,v} D)
    (B : Nat → Nat → D → ℝ≥0∞)
    (hbreak : M.regularᶜ ⊆ (⋃ m, {a | (⨆ n, B m n a) = ∞}))
    (hnull : ∀ m, μ {a | (⨆ n, B m n a) = ∞} = 0)
    (hlift : μ (M.regular \ M.admitted) = 0) :
    CoverageRoute μ M := by
  have hfailure : μ M.regularᶜ = 0 :=
    NativeImports.Nativizer02.MeasureFoundation.measure_mono_null hbreak
      ((NativeImports.Nativizer02.OuterNullCore.outerMeasure_iUnion_null_iff μ.toOuterMeasure).2 hnull)
  have hgap : μ (Set.univ \ M.regular) = 0 := by
    have hset : Set.univ \ M.regular = M.regularᶜ :=
      NativeImports.Nativizer05.IndexedSetCore.univ_diff_eq_compl M.regular
    rw [hset]
    exact hfailure
  have hregular : μ M.regular = 1 :=
    full_of_null_gap μ measure_univ hgap
  exact full_of_null_gap μ hregular hlift

end BTierLeanTreeMirror.MMSM
