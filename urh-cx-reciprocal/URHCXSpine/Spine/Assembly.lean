import URHCXSpine.Spine.Families
import URHCXSpine.Spine.Descent
import UniversalRH.Statement

/-! Stages 7 and 8. Every completed mark has an original and a dual readout.
The code never reflects an arbitrary finite-part zero on the left. -/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine
open LanglandsAssembly TheEndOfRH

variable {T : Tower} {F : Families T}

structure Registry (F : Families T) where
  Motive : Type
  Auxiliary : Type
  motive : Motive → ℂ → ℤ
  cofactor : Auxiliary → ℂ → ℤ

/-- Orders of the summands of a finite isobaric sum, or a singleton. -/
def component (R : Registry F) : Base F ⊕ R.Motive → ℂ → ℤ
  | .inl b => baseOrder F b
  | .inr m => R.motive m

theorem stage7 (R : Registry F) (old : ∀ i, UnitOn (baseOrder F i))
    (cx : CX_5 (baseOrder F) R.motive R.cofactor) :
    ∀ i, NoZero (component R i) := by
  have leaves : ∀ i, NoZero (baseOrder F i) := fun i => (old i).noZero
  have motives := motives_of_CX_5 leaves cx
  intro i
  cases i with
  | inl b => exact leaves b
  | inr m => exact motives m

/-- Both lists of summands are fixed independently of the point.
false denotes the object itself, true denotes its reflected dual. -/
structure Occurrence (R : Registry F) (U : UniversalCompletedLFamily) where
  count : U.Object → Bool → ℕ
  part : ∀ X d, Fin (count X d) → Base F ⊕ R.Motive

variable {R : Registry F} {U : UniversalCompletedLFamily}

def Occurrence.order (L : Occurrence R U) (X : U.Object) (d : Bool) (z : ℂ) : ℤ :=
  ∑ i, component R (L.part X d i) z

/-- The arithmetic realization must include every intended object and
supply the true completed marks. These are the required consequences of
completion and the functional equation at those marks. -/
def Occurrence.Readout (L : Occurrence R U) : Prop :=
  ∀ X z, U.nontrivialZero X z →
    (0 < z.re ∧ z.re < 1) ∧ 0 < L.order X false z ∧ 0 < L.order X true (1 - z)

theorem stage8 (L : Occurrence R U) (readout : L.Readout)
    (old : ∀ i, NoZero (component R i)) : UNIVERSAL_RH U := by
  have no : ∀ (X : U.Object) (d : Bool), NoZero (L.order X d) := by
    intro X d z hz
    unfold Occurrence.order
    exact Finset.sum_nonpos (fun i _ => old (L.part X d i) z hz)
  intro X z mark
  obtain ⟨⟨lo, hi⟩, direct, reflected⟩ := readout X z mark
  rcases lt_trichotomy z.re (1 / 2) with left | line | right
  · have hz : Right (1 - z) := by
      unfold Right
      rw [Complex.sub_re, Complex.one_re]
      constructor <;> linarith
    exact False.elim ((not_lt_of_ge (no X true (1-z) hz)) reflected)
  · exact line
  · exact False.elim ((not_lt_of_ge (no X false z ⟨right, hi⟩)) direct)

end URHCXSpine
end
