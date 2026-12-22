import URHCXReciprocal.Spine.Plan

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal
open LanglandsAssembly TheEndOfRH

/-! ## Independent identification of the intended objects

I must be the independently fixed full index. The map is defined on every
intended object, and surjectivity also accounts for every project object.
The equivalence of marks is separate from the functional equation readout.
-/

structure Identification (I : Type*) (genuine : I → ℂ → Prop)
    (U : UniversalCompletedLFamily) where
  realize : I → U.Object
  onto : Function.Surjective realize
  exactMarks : ∀ i z, U.nontrivialZero (realize i) z ↔ genuine i z

theorem full_iff {I : Type*} {genuine : I → ℂ → Prop}
    {U : UniversalCompletedLFamily} (e : Identification I genuine U) :
    UNIVERSAL_RH U ↔ ∀ i z, genuine i z → z.re = (1 : ℝ) / 2 := by
  constructor
  · intro h i z hz
    exact h (e.realize i) z ((e.exactMarks i z).mpr hz)
  · intro h X z hz
    obtain ⟨i, rfl⟩ := e.onto X
    exact h i z ((e.exactMarks i z).mp hz)

/-- Every directly tested right-side finite zero is a genuine completed
zero. Only the implication from URH back to the arithmetic test uses this. -/
def ReverseReadout {ι : Type*} (rows : ι → Test) (U : UniversalCompletedLFamily) : Prop :=
  ∀ i z, Right z → 0 < (rows i).newOrd z → ∃ X, U.nontrivialZero X z

theorem reverse_orders {ι : Type*} {rows : ι → Test} {U : UniversalCompletedLFamily}
    (reverse : ReverseReadout rows U) (law : UNIVERSAL_RH U) :
    ∀ i, NoZero (rows i).newOrd := by
  intro i z hz
  apply le_of_not_gt
  intro pos
  obtain ⟨X, mark⟩ := reverse i z hz pos
  exact (ne_of_gt hz.1) (law X z mark)

/-- Convenience input for the converse. The converse needs no `Plan`
and no arithmetic premise about prime errors. -/
theorem quiet_of_urh {ι : Type*} {rows : ι → Test} {U : UniversalCompletedLFamily}
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (regular : ∀ i, RegularGrowth (a i)) (reverse : ReverseReadout rows U)
    (law : UNIVERSAL_RH U) : ∀ i, Quiet (rows i) :=
  fun i => quiet_of_regular (a i) (codes i) (regular i) (reverse_orders reverse law i)

end URHCXSpine.Reciprocal
end
