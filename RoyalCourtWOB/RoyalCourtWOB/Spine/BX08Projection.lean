import RoyalCourtWOB.Spine.BX08
import RoyalCourtWOB.Spine.BX01

/-!
Project the common product filter at one coordinate. A coded dense
family in the complementary extension need not be an old set of trees.
Use a ground relation announcing membership and then replace only j.
-/
namespace RoyalCourtWOB.ProductModel

open Codes TreeBook
set_option autoImplicit false
noncomputable section

universe u v w

variable {ι : Type u} [LinearOrder ι] {B : TreeBook ι}
    {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
    {S : ProductSpace old Q N} {H : ProductPoint S} {j : OldIndex old} {a : Vertex}

/-- Force membership of an old condition in a dense family using only
the other coordinates. The named family may be replaced by the full
order off the condition forcing density. The last field concerns an
old subset of the entire product. -/
structure DenseName (H : ProductPoint S) (B : TreeBook ι) (a : Vertex)
    (j : OldIndex old) (D : Set (SampleTree B a (H.branch j))) where
  announces : Q → SampleTree B a (H.branch j) → Prop
  refineAway : ∀ p, ∀ T : SampleTree B a (H.branch j),
    ∃ r, (∀ k, k ≠ j → S.body r k ⊆ S.body p k) ∧
      ∃ U : SampleTree B a (H.branch j), U.val ⊆ T.val ∧ announces r U
  stable : ∀ r U, announces r U → ∀ q,
    (∀ k, k ≠ j → S.body q k ⊆ S.body r k) → announces q U
  sound : ∀ r ∈ H.filter, ∀ U, announces r U → U ∈ D
  oldTest : H.coded {q | ∃ U, announces q U ∧ S.body q j ⊆ U.val}

/-- Tree codes must support substitution at a single coordinate.
No assumption that an image branch itself is generic occurs here. -/
structure Factor (H : ProductPoint S) (B : TreeBook ι) (a : Vertex)
    (j : OldIndex old) where
  listing : ListedImages B
  listed : ∀ q, ∃ i, Set.range (B.embed i) = S.body q j
  replaceAt : ∀ r, ∀ U : SampleTree B a (H.branch j),
    ∃ q, S.body q j = U.val ∧ ∀ k, k ≠ j → S.body q k = S.body r k
  coded : Set (SampleTree B a (H.branch j)) → Prop
  pulls : ∀ i b D, coded D →
    coded (pullTrees (S := B.sampleStage a (H.branch j)) (B.imageAt i b) D)
  pairs : ∀ T U : SampleTree B a (H.branch j),
    coded (treeSides (S := B.sampleStage a (H.branch j)) T ∩
      treeSides (S := B.sampleStage a (H.branch j)) U)
  names : ∀ D, coded D → TreeDense (S := B.sampleStage a (H.branch j)) D →
    RefinementOpen (S := B.sampleStage a (H.branch j)) D →
    Nonempty (DenseName H B a j D)

def projection (H : ProductPoint S) (B : TreeBook ι) (a : Vertex)
    (j : OldIndex old) : Set (SampleTree B a (H.branch j)) :=
  {T | ∃ q ∈ H.filter, S.body q j ⊆ T.val}

namespace Factor

variable (F : Factor H B a j)

def tree (p : Q) : SampleTree B a (H.branch j) := ⟨S.body p j,F.listed p⟩

include F in
theorem lift_dense {D : Set (SampleTree B a (H.branch j))} (d : DenseName H B a j D) :
    S.digits.DenseDigits {q | ∃ U, d.announces q U ∧ S.body q j ⊆ U.val} := by
  intro p
  obtain ⟨r,hr,U,hu,h⟩ := d.refineAway p (F.tree p)
  obtain ⟨q,hq,he⟩ := F.replaceAt r U
  have off : ∀ k, k ≠ j → S.body q k ⊆ S.body r k := by
    intro k hk
    exact fun _ hx => (he k hk) ▸ hx
  refine ⟨q,?_,U,d.stable r U h q off,?_⟩
  · intro k
    by_cases hk : k = j
    · subst k
      rw [hq]
      exact hu
    · exact Set.Subset.trans (off k hk) (hr k hk)
  · exact fun _ hx => hq ▸ hx

theorem generic : GenericOn (S := B.sampleStage a (H.branch j))
    F.coded (projection H B a j) where
  up := by
    rintro T ⟨p,hp,h⟩ U ht
    exact ⟨p,hp,Set.Subset.trans h ht⟩
  directed := by
    rintro T ⟨p,hp,ht⟩ U ⟨q,hq,hu⟩
    obtain ⟨r,hr,hrp,hrq⟩ := H.directed p hp q hq
    exact ⟨F.tree r,⟨r,hr,Set.Subset.rfl⟩,
      Set.Subset.trans (hrp j) ht,Set.Subset.trans (hrq j) hu⟩
  meets := by
    intro D hc hd ho
    obtain ⟨d⟩ := F.names D hc hd ho
    obtain ⟨q,hq,U,hu,hs⟩ := H.meet _ d.oldTest (F.lift_dense d)
    exact ⟨U,⟨q,hq,hs⟩,d.sound q hq U hu⟩

def coordinate : Coordinate B a (H.branch j) where
  listing := F.listing
  coded := F.coded
  pulls := F.pulls
  pairs := F.pairs
  base := projection H B a j
  generic := F.generic
  through := by
    rintro T ⟨p,hp,h⟩
    exact h (H.lies p hp j)

end Factor
end
end RoyalCourtWOB.ProductModel
