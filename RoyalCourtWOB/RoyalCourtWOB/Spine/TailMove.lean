import RoyalCourtWOB.Spine.SampleHull
import RoyalCourtWOB.Spine.TapeWorld

/-! Move an individual positive condition to be compatible with any
chosen condition. Only preservation of the specified formula is needed.
No isomorphism between entire cones is used on this route. -/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

namespace BitForcing

variable {Q : Type} (F : BitForcing Q)

structure Moves where
  allowed : (Q → Q) → Prop
  compatible : ∀ p q, ∃ f r, allowed f ∧ F.stronger r (f p) ∧ F.stronger r q
  invariant : ∀ f, allowed f → ∀ p, F.positive p → F.positive (f p)

theorem Moves.positive_dense {F : BitForcing Q} (m : F.Moves)
    (h : ∃ p, F.positive p) : F.Dense {q | F.positive q} := by
  obtain ⟨p,hp⟩ := h
  intro q
  obtain ⟨f,r,hf,hr,hq⟩ := m.compatible p q
  exact ⟨r,hq,F.persist r (f p) hr (m.invariant f hf p hp)⟩

theorem Moves.truth_iff {F : BitForcing Q} (m : F.Moves) {P : Prop}
    (g : GenericBit F P) : (∃ p, F.positive p) ↔ P := by
  constructor
  · intro hp
    obtain ⟨q,b,hq,hb⟩ := g.truth
    apply hb.mpr
    cases b with
    | true => rfl
    | false =>
      obtain ⟨r,hr,hpos⟩ := m.positive_dense hp q
      exact (hq r hr hpos).elim
  · intro h
    obtain ⟨p,_,hm⟩ := g.value.mp h
    exact ⟨p,g.sound p hm⟩

end BitForcing

namespace Codes.Ramified

open TreeBook
universe u

variable {ι : Type u} [LinearOrder ι] {B : TreeBook ι} {a z : Vertex}

/-- External forcing semantics. In particular soundness for both
first-stage decisions must be shown with the indicated parameters. -/
structure TermForcing (R : SeedTransport B a z) (E : Atoms) (t : Recipe) where
  Condition : Vertex → Type
  tail : ∀ y, BitForcing (Condition y)
  move : ∀ y, (B.sampleStage a z).generic y → (tail y).Moves
  interpretation : ∀ y, (B.sampleStage a z).generic y →
    Nonempty (GenericBit (tail y) (t.query E (pairVertex a y)))
  forces : SampleTree B a z → Prop
  monotone : ∀ T U : SampleTree B a z, U.val ⊆ T.val → forces T → forces U
  decisionCode : R.target (treeDecisions (S := B.sampleStage a z) forces)
  yes : ∀ y, (B.sampleStage a z).generic y → ∀ T : SampleTree B a z,
    y ∈ T.val → forces T → ∃ p, (tail y).positive p
  no : ∀ y, (B.sampleStage a z).generic y → ∀ T : SampleTree B a z,
    y ∈ T.val → (∀ U : SampleTree B a z, U.val ⊆ T.val → ¬ forces U) →
      ¬ ∃ p, (tail y).positive p

namespace TermForcing

variable {R : SeedTransport B a z} {E : Atoms} {t : Recipe}
    (K : TermForcing R E t)

def first : FirstStageBit (B.sampleStage a z) (fun y => ∃ p, (K.tail y).positive p) :=
  R.firstBit _ K.forces K.monotone K.decisionCode K.yes K.no

include K in
theorem evaluate (y : Vertex) (hy : (B.sampleStage a z).generic y) :
    (∃ p, (K.tail y).positive p) ↔ t.query E (pairVertex a y) := by
  obtain ⟨g⟩ := K.interpretation y hy
  exact (K.move y hy).truth_iff g

include K in
theorem open_query :
    (B.sampleStage a z).BranchOpen (fun y => t.query E (pairVertex a y)) := by
  intro T ht y hy hg h
  obtain ⟨U,hu,hut,hyu,hh⟩ := K.first.branchOpen T ht y hy hg ((K.evaluate y hg).mpr h)
  exact ⟨U,hu,hut,hyu,fun x hx hgen => (K.evaluate x hgen).mp (hh x hx hgen)⟩

end TermForcing
end Codes.Ramified
end
end RoyalCourtWOB
