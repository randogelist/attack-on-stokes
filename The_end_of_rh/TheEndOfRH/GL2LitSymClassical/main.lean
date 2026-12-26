import TheEndOfRH.GL2LitSymClassical.Spine.Blocks
import TheEndOfRH.GL2LitSymClassical.Spine.Poles
import TheEndOfRH.GL2LitSymClassical.Spine.Supplier

/-!
R07 GL₂, follow-up to 74842558d33f7e39fb65f495fbba36d56dceae0c.
This is a reduction. The local classification and the analytic input
functions for the actual spectral realization are still parameters.
No assertion about a lift is used to assemble either r3 hypothesis.
-/

set_option autoImplicit false

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler
open scoped NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Separate entry points for the classical proof. No functorial lift
existence, global temperedness or grid inequality is part of this record. -/
structure ClassicalData (P : Parameters K) where
  rankTwo : RankTwoData P
  blocks : Blocks P
  poles : TwoEulerPoles K
  riesz : ∀ F, RieszIdentity P F

theorem classical_attachments {P : Parameters K} (h : ClassicalData P) :
    LocalLaws P ∧ ∀ F, Nonempty (Comparison P F) :=
  ⟨buildLocalLaws h.rankTwo h.blocks h.poles.means, fun F => ⟨(h.riesz F).comparison⟩⟩

/-- This needs only the local presentation and the two Euler poles. -/
theorem GL2_ALL_PLACES_FROM_BLOCKS (D : FamilyData.{u})
    (rt : ∀ (L : Type u) [Field L] [NumberField L], RankTwoData (D.dataAt L))
    (bl : ∀ (L : Type u) [Field L] [NumberField L], Blocks (D.dataAt L))
    (poles : ∀ (L : Type u) [Field L] [NumberField L], TwoEulerPoles L)
    (cx : CX_LIT_SYM D) :
    ∀ (L : Type u) [Field L] [NumberField L] (π : CuspTwo L) (v : Place L),
      (D.dataAt L).theta π v = 0 := by
  refine GL2_ALL_PLACES_OF_CX_LIT_SYM D ?_ cx
  intro L _ _
  exact buildLocalLaws (rt L) (bl L) (poles L).means

/-- ClassicalData is explicit until its canonical realization is built. -/
theorem GL2_WX03_FROM_CLASSICAL_DATA (D : FamilyData.{u})
    (h : ∀ (L : Type u) [Field L] [NumberField L], ClassicalData (D.dataAt L))
    (cx : CX_LIT_SYM D) : R07GL2.GoodEuler.WX03.{u} := by
  refine GL2_WX03_OF_CX_LIT_SYM D ?_ ?_ cx
  · intro L _ _
    exact (classical_attachments (h L)).1
  · intro L _ _ F
    exact (classical_attachments (h L)).2 F

end R07GL2.LitSym
