import BTierLeanTreeMirror.NativeImports.Nativizer02.CountableCore
import BTierLeanTreeMirror.NativeImports.Nativizer05.NullPredicateCore

/-!
# Null ideal of an actual outer measure

The numerical zero and subadditivity laws are supplied by the existing
outer-measure fields and local countable-subadditivity theorem.
This adapter deliberately does not import the canonical Measure,
MeasurableSpace, NullMeasurableSet or almost-everywhere filter layer.
Prepared source; no native compiler receipt.
-/
open Set MeasureTheory ENNReal
open scoped ENNReal BigOperators
set_option autoImplicit false

noncomputable section

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore

universe u v
variable {D : Type u} {I : Type v}

theorem outerMeasure_iUnion_null_iff (m : OuterMeasure D) [Countable I]
    {f : I → Set D} : m (⋃ i, f i) = 0 ↔ ∀ i, m (f i) = 0 := by
  constructor
  · intro h i
    exact eq_bot_mono (m.mono (subset_iUnion f i)) h
  · intro h
    have hle : m (⋃ i, f i) ≤ 0 := by
      simpa only [h, tsum_zero] using CountableCore.outerMeasure_iUnion_le m f
    exact le_antisymm hle bot_le

/-- Realize the native sigma-ideal with the given outer measure. -/
def ofOuterMeasure (m : OuterMeasure D) : Nativizer05.NullPredicateCore.NullIdeal D where
  isNull := fun s => m (s : Set D) = 0
  empty_mem := m.empty
  downward := fun h hn => eq_bot_mono (m.mono h) hn
  union_nat := fun f hf => (outerMeasure_iUnion_null_iff m (f := f)).2 hf

/-- The native inclusion of union errors plus actual countable nullity
supplies congruence for every countable family. -/
theorem aeEq_iUnion_countable (m : OuterMeasure D) [Countable I]
    {f g : I → Set D}
    (h : ∀ i, (ofOuterMeasure m).AEEq (f i) (g i)) :
    (ofOuterMeasure m).AEEq (⋃ i, f i) (⋃ i, g i) := by
  constructor
  · exact (ofOuterMeasure m).downward
      (Nativizer05.NullPredicateCore.iUnion_diff_subset f g)
      ((outerMeasure_iUnion_null_iff m (f := fun i => f i \ g i)).2 (fun i => (h i).1))
  · exact (ofOuterMeasure m).downward
      (Nativizer05.NullPredicateCore.iUnion_diff_subset g f)
      ((outerMeasure_iUnion_null_iff m (f := fun i => g i \ f i)).2 (fun i => (h i).2))

end BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore
