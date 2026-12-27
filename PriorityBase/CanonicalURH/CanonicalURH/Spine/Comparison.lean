import CanonicalURH.Spine.Registry
import UniversalRH.AxiomaticContext
import TheEndOfRH.Core.Family

/-! BX07. Pointwise coverage, exact row identification and comparison
with the selected project universe are three separate statements. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH
open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open URHCXSpine.Reciprocal

def unionMarks (U : UniversalCompletedLFamily) : Set ℂ :=
  {z | ∃ u : U.Object, U.nontrivialZero u z}

theorem universal_line (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH U ↔ Line (unionMarks U) := by
  constructor
  · rintro h z ⟨u,hz⟩
    exact h u z hz
  · intro h u z hz
    exact h z ⟨u,hz⟩

theorem cover_iff (U V : UniversalCompletedLFamily) :
    ZeroCover U V ↔ unionMarks U ⊆ unionMarks V := by
  constructor
  · rintro h z ⟨u,hz⟩
    exact h u z hz
  · intro h u z hz
    exact h ⟨u,hz⟩

theorem uniform_test_iff (A B : Set ℂ) :
    (∀ P : ℂ → Prop, (∀ z ∈ A, P z) ↔ ∀ z ∈ B, P z) ↔ A = B := by
  constructor
  · intro h
    exact Set.Subset.antisymm ((h (· ∈ B)).mpr (fun _ hz => hz))
      ((h (· ∈ A)).mp (fun _ hz => hz))
  · rintro rfl _
    exact Iff.rfl

theorem uniform_real_test_iff (A B : Set ℂ) :
    (∀ P : ℝ → Prop, (∀ z ∈ A, P z.re) ↔ ∀ z ∈ B, P z.re) ↔ reSet A = reSet B := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (h (· ∈ reSet B)).mpr (fun w hw => ⟨w,hw,rfl⟩) z hz
    · rintro _ ⟨z,hz,rfl⟩
      exact (h (· ∈ reSet A)).mp (fun w hw => ⟨w,hw,rfl⟩) z hz
  · intro he P
    constructor
    · intro h z hz
      have hm : z.re ∈ reSet A := he.symm ▸ (show z.re ∈ reSet B from ⟨z,hz,rfl⟩)
      obtain ⟨w,hw,hre⟩ := hm
      exact hre ▸ h w hw
    · intro h z hz
      have hm : z.re ∈ reSet B := he ▸ (show z.re ∈ reSet A from ⟨z,hz,rfl⟩)
      obtain ⟨w,hw,hre⟩ := hm
      exact hre ▸ h w hw

namespace Registry
variable {D : Type*} (R : Registry D)

theorem identification_marks {U : UniversalCompletedLFamily}
    (e : Identification R.Completed R.marks U) :
    R.allMarks = unionMarks U := by
  ext z
  constructor
  · rintro ⟨j,h⟩
    exact ⟨e.realize j,(e.exactMarks j z).mpr h⟩
  · rintro ⟨u,h⟩
    obtain ⟨j,rfl⟩ := e.onto u
    exact ⟨j,(e.exactMarks j z).mp h⟩

theorem complete_identified {U : UniversalCompletedLFamily}
    (e : Identification R.Completed R.marks U) :
    R.CompleteURH ↔ R.Total ∧ UNIVERSAL_RH U :=
  and_congr_right fun _ => full_identified R.marks e

theorem compare (U : UniversalCompletedLFamily) :
    (R.Arithmetic ∧ Line (unionMarks U ∖ R.allMarks)) ↔
      (UNIVERSAL_RH U ∧ Line (R.allMarks ∖ unionMarks U)) := by
  rw [R.arithmetic_iff, universal_line]
  exact mismatch _ _

theorem compare_selected (s : R.Inputs) (t : Twists (R.zeros .cusp)) :
    (R.Arithmetic ∧ unionMarks selectedUniversal ⊆ R.allMarks) ↔
    (UNIVERSAL_RH selectedUniversal ∧ R.allMarks ⊆ unionMarks selectedUniversal ∪ H) := by
  rw [R.arithmetic_iff, universal_line, R.reduce s]
  exact selected_comparison t _ _

theorem beyond_selected (s : R.Inputs) (c : R.ClassicalTotal)
    (hu : UNIVERSAL_RH selectedUniversal) :
    R.CompleteURH ↔ R.MotiveTotal ∧
      Line (R.zeros .cusp ∖ unionMarks selectedUniversal) ∧
      Line (R.zeros .motive ∖ (unionMarks selectedUniversal ∪ R.zeros .cusp)) := by
  rw [CompleteURH, R.total_split, and_iff_right c, R.arithmetic_iff, R.reduce s]
  exact and_congr_right fun _ => selected_remainder ((universal_line _).mp hu) _ _

#print axioms identification_marks
#print axioms complete_identified
#print axioms compare
#print axioms compare_selected
#print axioms beyond_selected

end Registry
end CanonicalURH
end
