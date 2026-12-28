import RoyalCourtWOB.Spine.BX06
import RoyalCourtWOB.Spine.BX08Projection

/-!
The body order in equation (5). Use the old list of Cantor copies and
a predicate on old functions. Countability is explicit. Membership of
a function in the ground is a separate predicate, so no closure under
new countable sequences is presumed. We prove the single-coordinate
factorization in equation (17) on codes and on the refinement order.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Fusion FiniteRoute TreeBook
set_option autoImplicit false
noncomputable section

universe u

variable {ι : Type u} [LinearOrder ι] {old : Family} [LinearOrder (OldIndex old)]
    {B : TreeBook ι}

structure ReadingCode (old : Family) where
  indices : ℕ → OldIndex old
  map : BinaryReading

structure BookProduct (old : Family) [LinearOrder (OldIndex old)] (B : TreeBook ι) where
  top : ι
  full : Set.range (B.embed top) = Set.univ
  codes : (OldIndex old → ι) → Prop
  unitCode : codes (fun _ => top)
  edit : ∀ x, codes x → ∀ (j : OldIndex old) (i : ι), codes (Function.update x j i)
  names : ReadingCode old → Prop
  oldSamples : ∀ i m, old (vertexCode (B.embed i (seedAt m)))

namespace BookProduct

variable (A : BookProduct old B)

abbrev Condition := {q : OldIndex old → ι // A.codes q ∧ {j | q j ≠ A.top}.Countable}

abbrev Name := {t : ReadingCode old // A.names t}

def fullCondition : A.Condition :=
  ⟨fun _ => A.top,A.unitCode,by simp⟩

def replace (p : A.Condition) (j : OldIndex old) (i : ι) : A.Condition := by
  refine ⟨Function.update p.val j i,A.edit _ p.property.1 j i,?_⟩
  apply (p.property.2.insert j).mono
  intro k hk
  by_cases e : k = j
  · exact Or.inl e
  · right
    change Function.update p.val j i k ≠ A.top at hk
    rwa [Function.update_of_ne e] at hk

theorem at_replace (p : A.Condition) (j : OldIndex old) (i : ι) :
    (A.replace p j i).val j = i := by
  change Function.update p.val j i j = i
  exact Function.update_self j i p.val

theorem off_replace (p : A.Condition) {j k : OldIndex old} (i : ι) (h : k ≠ j) :
    (A.replace p j i).val k = p.val k := by
  change Function.update p.val j i k = p.val k
  exact Function.update_of_ne h _ _

abbrev Complement (j : OldIndex old) := {p : A.Condition // p.val j = A.top}

def erase (j : OldIndex old) (p : A.Condition) : A.Complement j :=
  ⟨A.replace p j A.top,A.at_replace p j A.top⟩

def factorization (j : OldIndex old) : A.Condition ≃ A.Complement j × ι where
  toFun p := (A.erase j p,p.val j)
  invFun u := A.replace u.1.val j u.2
  left_inv := by
    intro p
    apply Subtype.ext
    funext k
    change (A.replace (A.replace p j A.top) j (p.val j)).val k = p.val k
    by_cases h : k = j
    · subst k
      exact A.at_replace _ _ _
    · rw [A.off_replace _ _ h,A.off_replace _ _ h]
  right_inv := by
    rintro ⟨q,i⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext k
      change (A.replace (A.replace q.val j i) j A.top).val k = q.val.val k
      by_cases h : k = j
      · subst k
        exact (A.at_replace _ _ _).trans q.property.symm
      · rw [A.off_replace _ _ h,A.off_replace _ _ h]
    · exact A.at_replace q.val j i

def space : ProductSpace old A.Condition A.Name where
  body p j := Set.range (B.embed (p.val j))
  useCoord t := t.val.indices
  reading t := t.val.map
  liftPrefix := by
    rintro p j _ ⟨x,rfl⟩ d
    obtain ⟨m,_,he⟩ := Matching.seed_in_cell (B.cont (p.val j)) d
      (c := stem 0 x) (x := x) rfl
    exact ⟨_,⟨seedAt m,rfl⟩,A.oldSamples (p.val j) m,
      fun k hk => (congrFun he ⟨k,hk⟩).symm⟩

theorem body_perfect (p : A.Condition) (j : OldIndex old) :
    CantorBody (A.space.body p j) :=
  ⟨B.embed (p.val j),B.cont _,B.inj _,rfl⟩

theorem factor_order (j : OldIndex old) (p q : A.Condition) :
    A.space.below p q ↔
      A.space.below (A.erase j p).val (A.erase j q).val ∧
        A.space.body p j ⊆ A.space.body q j := by
  have off : ∀ r : A.Condition, ∀ k, k ≠ j →
      A.space.body (A.erase j r).val k = A.space.body r k := by
    intro r k hk
    exact congrArg (fun i => Set.range (B.embed i)) (A.off_replace r A.top hk)
  constructor
  · intro h
    refine ⟨?_,h j⟩
    intro k
    by_cases hk : k = j
    · subst k
      change Set.range (B.embed ((A.erase j p).val.val j)) ⊆
        Set.range (B.embed ((A.erase j q).val.val j))
      rw [(A.erase j p).property,(A.erase j q).property] <;> exact Set.Subset.rfl
    · rw [off p k hk,off q k hk]
      exact h k
  · rintro ⟨h,hj⟩ k
    by_cases hk : k = j
    · subst k
      exact hj
    · rw [← off p k hk,← off q k hk]
      exact h k

/-- The factor data left after the order calculation. In particular
the caller supplies names for the coded dense sets, not a projected
generic filter or a family of transformed generic branches. -/
structure ComplementCodes (H : ProductPoint A.space) (a : Vertex) (j : OldIndex old) where
  listing : ListedImages B
  coded : Set (SampleTree B a (H.branch j)) → Prop
  pulls : ∀ i b D, coded D →
    coded (pullTrees (S := B.sampleStage a (H.branch j)) (B.imageAt i b) D)
  pairs : ∀ T U : SampleTree B a (H.branch j),
    coded (treeSides (S := B.sampleStage a (H.branch j)) T ∩
      treeSides (S := B.sampleStage a (H.branch j)) U)
  names : ∀ D, coded D → TreeDense (S := B.sampleStage a (H.branch j)) D →
    RefinementOpen (S := B.sampleStage a (H.branch j)) D →
    Nonempty (DenseName H B a j D)

def factor {H : ProductPoint A.space} {a : Vertex} {j : OldIndex old}
    (d : A.ComplementCodes H a j) : Factor H B a j where
  listing := d.listing
  listed := fun q => ⟨q.val j,rfl⟩
  replaceAt := by
    intro r U
    obtain ⟨i,hi⟩ := U.property
    refine ⟨A.replace r j i,?_,?_⟩
    · exact (congrArg (fun k => Set.range (B.embed k)) (A.at_replace r j i)).trans hi
    · intro k hk
      exact congrArg (fun t => Set.range (B.embed t)) (A.off_replace r i hk)
  coded := d.coded
  pulls := d.pulls
  pairs := d.pairs
  names := d.names

end BookProduct
end
end RoyalCourtWOB.ProductModel
