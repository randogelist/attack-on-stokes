import RoyalCourtWOB.Spine.BX01
import RoyalCourtWOB.Spine.BX03

/-!
BX04. Construct the request coding from separate injections, restrict
the digit language to old arguments, and derive the exact r7 schedule.
All ground operations are interpreted on the same product point.
-/
namespace RoyalCourtWOB.ProductModel

open Codes
set_option autoImplicit false
noncomputable section

universe v w

variable {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}

/-- Defaults for invalid codes do not affect the left inverses. -/
def requestBook [Nonempty N] [Nonempty Q]
    (wf : WellFounded (fun i j : OldIndex old => i < j))
    (name : N ↪ OldIndex old) (cond : Q ↪ OldIndex old)
    (join : ∀ s t, old s → old t → old (pairRows s t)) : RequestCodes old Q N where
  wf := wf
  name := name
  cond := cond
  readName := Function.invFun (fun a => (name a).real)
  readCond := Function.invFun (fun p => (cond p).real)
  read_name := Function.leftInverse_invFun
    (show Function.Injective (fun a => (name a).real) from
      fun _ _ h => name.injective (OldIndex.eq_of_real h))
  read_cond := Function.leftInverse_invFun
    (show Function.Injective (fun p => (cond p).real) from
      fun _ _ h => cond.injective (OldIndex.eq_of_real h))
  join := join

variable {P : DigitOrder Q N} {G : DigitInterpretation P}
  {R : RequestCodes old Q N} {L : InitialListings (OldIndex old)}

/-- In a ground interpretation the tests can only access the old part
of the real domain. No set of new reals needs to have an old code. -/
structure RestrictedTests (old : Family) (P : DigitOrder Q N)
    (G : DigitInterpretation P) (ground : Family → Prop) where
  digit : (Q → OldIndex old → ℕ → Prop) → Prop
  test : (Q → OldIndex old → Prop) → Prop
  oldOnly : ∀ B, ground B → ∀ s, B s → old s
  bits : ∀ a b, digit (fun q _ n => P.bit q a n b)
  bounded : ∀ f, digit f → test (fun q i => ∀ n ∈ i.real, f q i n)
  union : ∀ f g, test f → test g → test (fun q i => f q i ∨ g q i)
  project : ∀ B f, ground B → test f →
    G.coded {q | ∃ i : OldIndex old, B i.real ∧ f q i}

theorem RestrictedTests.language {ground : Family → Prop}
    (T : RestrictedTests old P G ground) : DecisionLanguage P G ground := by
  refine ⟨fun f => T.digit (fun q i n => f q i.real n),
    fun f => T.test (fun q i => f q i.real), T.bits, ?_, ?_, ?_⟩
  · intro f hf
    exact T.bounded (fun q i n => f q i.real n) hf
  · intro f g hf hg
    exact T.union (fun q i => f q i.real) (fun q i => g q i.real) hf hg
  · intro B f hb hf
    have eq : {q | ∃ s, B s ∧ f q s} =
        {q | ∃ i : OldIndex old, B i.real ∧ f q i.real} := by
      ext q
      constructor
      · rintro ⟨s,hs,h⟩
        exact ⟨⟨s,T.oldOnly B hb s hs⟩,hs,h⟩
      · rintro ⟨i,hi,h⟩
        exact ⟨i.real,hi,h⟩
    rw [eq]
    exact T.project B (fun q i => f q i.real) hb hf

structure GroundData (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (G : DigitInterpretation P) (L : InitialListings (OldIndex old)) where
  ground : Family → Prop
  closure : GroundClosure old L ground
  requests : ground (R.requests P)
  tests : RestrictedTests old P G ground

theorem GroundData.rules (D : GroundData R P G L) : GroundRules R P G L :=
  ⟨D.ground,D.closure,D.requests,D.tests.language⟩

theorem GroundData.rows (D : GroundData R P G L) :
    D.ground (GroundRows.rowGraph (R.agenda.levels P old (oldOrder old))) :=
  GroundRows.canonical_graph R P D.closure.recursion D.requests

theorem BX04 (D : GroundData R P G L) (F : ProductFusion P old) :
    Scheduled R.agenda P old (oldOrder old) G :=
  D.rules.schedule (BX03 F)

theorem BX04_meets (D : GroundData R P G L) (F : ProductFusion P old) (a : N) :
    ∃ q, q ∈ G.generic ∧ q ∈ decisionSet P (R.agenda.levels P old (oldOrder old)) a :=
  D.rules.meets (BX03 F) a

end
end RoyalCourtWOB.ProductModel
