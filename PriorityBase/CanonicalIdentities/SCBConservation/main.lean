import SCBConservation.core
import SCBConservation.Spine.Native

/-!
SCB conservation under CH and GCH, PreLean r1.

The proof predicate is the finite Hilbert judgment of Spine.Deduction.
The statement in the language of ZFC is separated from its standard
physical meaning in Lean. No step converts a ZFC proof directly to a
true statement about the ambient physical system.
-/
set_option autoImplicit false
namespace SCBConservation

/-- A direct object-language presentation of SCB and its proposed
reduction. A Lean equivalence in the standard universe alone would
not discharge the required proof in the object theory. -/
structure Presentation where
  S : F
  closed : S.Closed
  D : Test
  reduction : Proves ZFC (S.bi D.statement)

/-- Choosing the finite presentation itself has a literal proof of its
identity. This does not select or certify a checker for fluid dynamics. -/
def Presentation.ofTest (D : Test) : Presentation where
  S := D.statement
  closed := HF.sentence_closed D.closed
  D := D
  reduction := Proves.selfBi ZFC D.statement

/-- The requested three-theory provability chain. -/
theorem main (P : Presentation) (complete : BaseCompleteness) (L : ConstructibleCore) :
    (Proves ZFC_GCH P.S ↔ Proves ZFC_CH P.S) ∧
    (Proves ZFC_CH P.S ↔ Proves ZFC P.S) :=
  identified_chain P.D P.closed P.reduction complete L

theorem remove_GCH (P : Presentation) (complete : BaseCompleteness)
    (L : ConstructibleCore) : Proves ZFC_GCH P.S ↔ Proves ZFC P.S :=
  (main P complete L).1.trans (main P complete L).2

theorem remove_CH (P : Presentation) (complete : BaseCompleteness)
    (L : ConstructibleCore) : Proves ZFC_CH P.S ↔ Proves ZFC P.S :=
  (main P complete L).2

theorem refutations (P : Presentation) (complete : BaseCompleteness)
    (L : ConstructibleCore) : SameProofStrength P.S.neg :=
  negative_conservation (P.D.identify P.closed P.reduction) complete L

/-- This second endpoint relates the finite presentation directly to
native SCB, with each additional interpretation obligation exposed.
The first conjunct is about standard truth, the second about proofs. -/
theorem native_chain (D : Test)
    (checker : Native.ExactChecker D) (analysis : Native.Analysis)
    (complete : BaseCompleteness) (L : ConstructibleCore) :
    (Holds Standard.hf D.body ↔ SCBGoal01.SCB) ∧
    (Proves ZFC_GCH D.statement ↔ Proves ZFC_CH D.statement) ∧
    (Proves ZFC_CH D.statement ↔ Proves ZFC D.statement) :=
  ⟨Native.realizes checker analysis, arithmetic_chain D complete L⟩

/-- In the direct presentation retain both the object-theory reduction
and the external interpretation. Neither one is a proof of SCB. -/
theorem identified_native_chain (P : Presentation)
    (checker : Native.ExactChecker P.D) (analysis : Native.Analysis)
    (complete : BaseCompleteness) (L : ConstructibleCore) :
    (Holds Standard.hf P.D.body ↔ SCBGoal01.SCB) ∧
    Proves ZFC (P.S.bi P.D.statement) ∧
    (Proves ZFC_GCH P.S ↔ Proves ZFC_CH P.S) ∧
    (Proves ZFC_CH P.S ↔ Proves ZFC P.S) :=
  ⟨Native.realizes checker analysis, P.reduction, main P complete L⟩

end SCBConservation
