import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.ENNRealCore

/-!
# Normalized outer-measure mass

Normalization is the exact numerical condition m univ = 1, not a new
global assumption or a substitute for measurability. These results use
actual outer-measure fields and countable subadditivity. The canonical
probability receiver supplies its existing normalization field.
This root does not need the canonical Measure or probability typeclass.
Prepared source; no native compiler receipt.
-/
open Set MeasureTheory ENNReal
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.NormalizedMassCore

variable {D : Type*}

theorem mass_le_one (m : OuterMeasure D) (h : m Set.univ = 1) (s : Set D) :
    m s ≤ 1 :=
  (m.mono (subset_univ s)).trans_eq h

theorem one_le_mass_iff (m : OuterMeasure D) (h : m Set.univ = 1) (s : Set D) :
    1 ≤ m s ↔ m s = 1 :=
  ⟨fun hs => le_antisymm (mass_le_one m h s) hs, fun hs => hs ▸ le_rfl⟩

theorem mass_ne_top (m : OuterMeasure D) (h : m Set.univ = 1) (s : Set D) :
    m s ≠ ∞ :=
  ne_of_lt ((mass_le_one m h s).trans_lt one_lt_top)

/-- The complement formula needs actual complement additivity, not
normalization alone. -/
theorem complement_eq (m : OuterMeasure D) (h : m Set.univ = 1)
    (s : Set D) (hadd : m s + m sᶜ = m Set.univ) :
    m sᶜ = 1 - m s :=
  (Nativizer04.ENNRealCore.cancel_of_ne (mass_ne_top m h s)).eq_tsub_of_add_eq
    (by rw [add_comm]; exact hadd.trans h)

theorem complement_null_iff (m : OuterMeasure D) (h : m Set.univ = 1)
    (s : Set D) (hadd : m s + m sᶜ = m Set.univ) :
    m sᶜ = 0 ↔ m s = 1 := by
  rw [complement_eq m h s hadd, tsub_eq_zero_iff_le, one_le_mass_iff m h s]

/-- Binary subadditivity from the same local countable-subadditivity proof. -/
theorem union_le (m : OuterMeasure D) (s t : Set D) :
    m (s ∪ t) ≤ m s + m t := by
  have hu := CountableCore.outerMeasure_iUnion_le m (fun b : Bool => cond b s t)
  have he : (⋃ b : Bool, cond b s t) = s ∪ t := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · intro hx
      rcases hx with hs | ht
      · exact Set.mem_iUnion.mpr ⟨true,hs⟩
      · exact Set.mem_iUnion.mpr ⟨false,ht⟩
  rw [he] at hu
  simpa only [tsum_fintype, Fintype.sum_bool, cond, add_comm] using hu

/-- Full mass is transferred across a null directed gap. This works for
normalized outer measures and does not assume either set is measurable. -/
theorem full_of_null_gap (m : OuterMeasure D) (h : m Set.univ = 1)
    {W A : Set D} (hW : m W = 1) (hgap : m (W \ A) = 0) : m A = 1 := by
  apply le_antisymm (mass_le_one m h A)
  calc
    1 = m W := hW.symm
    _ ≤ m (A ∪ (W \ A)) :=
      m.mono (Nativizer05.IndexedSetCore.subset_union_diff W A)
    _ ≤ m A + m (W \ A) := union_le m A (W \ A)
    _ = m A := by rw [hgap, add_zero]

end BTierLeanTreeMirror.NativeImports.Nativizer02.NormalizedMassCore
