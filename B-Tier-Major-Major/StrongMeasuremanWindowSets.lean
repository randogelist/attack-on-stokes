import StrongMeasuremanWindowCore
import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation

/-! Set-valued trace images and their horizon restrictions. -/

open Set

namespace StrongMeasureman

universe u v w

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

/-- The admitted event on one window is the actual image of the readout. -/
def admitted (n : ℕ) : Set D := range (W.trace n)

theorem range_read (n : ℕ) : range (W.read n) = W.admitted n :=
  Set.ext (W.exists_class_iff n)

theorem admitted_antitone : Antitone W.admitted := fun _ _ h => W.shorten h

theorem exists_family_of_mem_iInter (a : D) (ha : a ∈ ⋂ n, W.admitted n) :
    ∃ c : W.Family, ∀ n, W.read n (c.atWindow n) = a :=
  W.exists_family_of_all_windows a (fun n => ha _ ⟨n, rfl⟩)

variable {G : Type w} {globalTrace : G → D}

theorem range_global_eq_iInter_cofinal (R : W.Realization globalTrace)
    {I : Type _} (horizon : I → Nat) (cofinal : ∀ n, ∃ i, n ≤ horizon i) :
    range globalTrace = ⋂ i, W.admitted (horizon i) := by
  apply Set.ext
  intro a
  have h := W.global_iff_cofinal_windows R a horizon cofinal
  constructor
  · intro hg _ ⟨i, hi⟩
    exact hi ▸ h.mp hg i
  · exact fun ha => h.mpr (fun i => ha _ ⟨i, rfl⟩)

theorem range_global_eq_iInter (R : W.Realization globalTrace) :
    range globalTrace = ⋂ n, W.admitted n :=
  W.range_global_eq_iInter_cofinal R id (fun n => ⟨n, Nat.le_refl n⟩)

end Windows
end StrongMeasureman
