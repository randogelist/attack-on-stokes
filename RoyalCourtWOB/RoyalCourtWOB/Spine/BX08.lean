import RoyalCourtWOB.Spine.TransportSeed

/-!
BX08. Factor out one coordinate. Conditions here are the listed bodies,
ordered by inclusion. The listing's closure under the ground operations
and genericity for the coded dense open families are explicit inputs.
The calculations below do not assume genericity of any transformed seed.
-/
namespace RoyalCourtWOB.ProductModel

open Codes TreeBook
set_option autoImplicit false
noncomputable section

universe u v
variable {ι : Type u} [LinearOrder ι]

/-- A listing of the old perfect bodies, interpreted on current branches.
These are exact images, including a code for the whole Cantor space. -/
structure ListedImages (B : TreeBook ι) : Prop where
  full : ∃ j, Set.range (B.embed j) = Set.univ
  image : ∀ i b j, ∃ k, Set.range (B.embed k) = B.imageAt i b '' Set.range (B.embed j)
  preimage : ∀ i b j, Set.range (B.embed j) ⊆ Set.range (B.imageAt i b) →
    ∃ k, Set.range (B.embed k) = B.imageAt i b ⁻¹' Set.range (B.embed j)
  cylinder : ∀ j c, ∃ k, Set.range (B.embed k) =
    Set.range (B.embed j ∘ CylinderExample.appendBits c)

variable {B : TreeBook ι} {a z : Vertex}

def ListedImages.geometry (L : ListedImages B) : SeedGeometry B where
  start := L.full.elim (fun j _ => ⟨j⟩)
  coded K := ∃ j, Set.range (B.embed j) = K
  forward := L.image
  backward := L.preimage
  restrict := L.cylinder
  listed := by
    rintro K ⟨j, hj⟩ _
    exact ⟨j, fun _ hx => hj ▸ hx⟩

namespace ListedImages

variable (L : ListedImages B)

/-- Push forward one actual listed body. -/
def send (a z : Vertex) (i : ι) (b : Bool) (T : SampleTree B a z) :
    SampleTree B a z :=
  ⟨B.imageAt i b '' T.val, by
    obtain ⟨j, hj⟩ := T.property
    rw [← hj]
    exact L.image i b j⟩

/-- Cone isomorphism as an equivalence. The order statement is below. -/
def coneEquiv (a z : Vertex) (i : ι) (b : Bool) :
    SampleTree B a z ≃ {U : SampleTree B a z // U.val ⊆ Set.range (B.imageAt i b)} where
  toFun T := ⟨L.send a z i b T, by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩⟩
  invFun U := ⟨B.imageAt i b ⁻¹' U.val.val, by
    obtain ⟨j, hj⟩ := U.val.property
    have hs : Set.range (B.embed j) ⊆ Set.range (B.imageAt i b) := by
      rw [hj]
      exact U.property
    rw [← hj]
    exact L.preimage i b j hs⟩
  left_inv := by
    intro T
    apply Subtype.ext
    apply Set.ext
    intro x
    change B.imageAt i b x ∈ B.imageAt i b '' T.val ↔ x ∈ T.val
    constructor
    · rintro ⟨y, hy, he⟩
      exact (B.image_embedding i b).2 he ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  right_inv := by
    intro U
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    intro y
    change y ∈ B.imageAt i b '' (B.imageAt i b ⁻¹' U.val.val) ↔ y ∈ U.val.val
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx⟩ := U.property hy
      exact ⟨x, show B.imageAt i b x ∈ U.val.val from hx.symm ▸ hy, hx⟩

theorem send_le_iff (i : ι) (b : Bool) (T U : SampleTree B a z) :
    (L.send a z i b T).val ⊆ (L.send a z i b U).val ↔ T.val ⊆ U.val := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h (show B.imageAt i b x ∈ B.imageAt i b '' T.val from
      ⟨x, hx, rfl⟩)
    exact (B.image_embedding i b).2 he ▸ hy
  · intro h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩

end ListedImages

/-- Coordinate filter required to meet only dense open tests represented
in the fixed complementary extension. -/
structure GenericOn {S : Stage} (coded : Set (FirstTree S) → Prop)
    (H : Set (FirstTree S)) : Prop where
  up : ∀ T ∈ H, ∀ U : FirstTree S, T.val ⊆ U.val → U ∈ H
  directed : ∀ T ∈ H, ∀ U ∈ H, ∃ V ∈ H, V.val ⊆ T.val ∧ V.val ⊆ U.val
  meets : ∀ D, coded D → TreeDense (S := S) D → RefinementOpen (S := S) D →
    ∃ T ∈ H, T ∈ D

/-- Input from product factorization, using the old forcing even in
the complementary extension. Closure of the coded tests is separate
from the requirement that the original filter meets them. -/
structure Coordinate (B : TreeBook ι) (a z : Vertex) where
  listing : ListedImages B
  coded : Set (SampleTree B a z) → Prop
  pulls : ∀ i b D, coded D →
    coded (pullTrees (S := B.sampleStage a z) (B.imageAt i b) D)
  pairs : ∀ T U : SampleTree B a z,
    coded (treeSides (S := B.sampleStage a z) T ∩ treeSides (S := B.sampleStage a z) U)
  base : Set (SampleTree B a z)
  generic : GenericOn (S := B.sampleStage a z) coded base
  through : ∀ T ∈ base, z ∈ T.val

namespace Coordinate

variable (C : Coordinate B a z)

def transport : SeedTransport B a z where
  geometry := C.listing.geometry
  source := C.coded
  target := C.coded
  pulls := C.pulls
  pairs := C.pairs
  seed := by
    intro D hc hd ho
    obtain ⟨T, ht, hm⟩ := C.generic.meets D hc hd ho
    exact ⟨T, hm, C.through T ht⟩

/-- Equation (18), valid for every filter that meets the coded tests.
The pair test at (T,T) is just the test of compatibility with T. -/
theorem mem_iff {H : Set (SampleTree B a z)}
    (hg : GenericOn (S := B.sampleStage a z) C.coded H)
    {y : Vertex} (hy : ∀ U ∈ H, y ∈ U.val) (T : SampleTree B a z) :
    T ∈ H ↔ y ∈ T.val := by
  refine ⟨hy T, ?_⟩
  intro ht
  have hc : C.coded (treeSides (S := B.sampleStage a z) T) := by
    simpa only [Set.inter_self] using C.pairs T T
  have ho : RefinementOpen (S := B.sampleStage a z) (treeSides (S := B.sampleStage a z) T) := by
    intro U hu V hv
    change U.val ⊆ T.val ∨ Disjoint U.val T.val at hu
    rcases hu with hs | hd
    · exact Or.inl (fun _ hx => hs (hv hx))
    · exact Or.inr (Set.disjoint_left.mpr (fun _ hx => Set.disjoint_left.mp hd (hv hx)))
  obtain ⟨U, hu, hs⟩ := hg.meets _ hc
    (C.listing.geometry.sides_dense (a := a) (z := z) T) ho
  change U.val ⊆ T.val ∨ Disjoint U.val T.val at hs
  rcases hs with hs | hd
  · exact hg.up U hu T hs
  · exact (Set.disjoint_left.mp hd (hy U hu) ht).elim

/-- Upward closure of the cone image. -/
def push (i : ι) (b : Bool) (H : Set (SampleTree B a z)) : Set (SampleTree B a z) :=
  {U | ∃ T ∈ H, (C.listing.send a z i b T).val ⊆ U.val}

def pull (i : ι) (b : Bool) (K : Set (SampleTree B a z)) : Set (SampleTree B a z) :=
  {T | C.listing.send a z i b T ∈ K}

theorem pull_push (i : ι) (b : Bool) :
    C.pull i b (C.push i b C.base) = C.base := by
  apply Set.ext
  intro T
  constructor
  · rintro ⟨U, hu, hs⟩
    exact C.generic.up U hu T ((C.listing.send_le_iff (a := a) (z := z) i b U T).mp hs)
  · exact fun ht => ⟨T, ht, Set.Subset.rfl⟩

theorem push_through (i : ι) (b : Bool) :
    ∀ U ∈ C.push i b C.base, B.imageAt i b z ∈ U.val := by
  rintro U ⟨T, ht, hs⟩
  exact hs ⟨z, C.through T ht, rfl⟩

theorem push_generic (i : ι) (b : Bool) :
    GenericOn (S := B.sampleStage a z) C.coded (C.push i b C.base) where
  up := by
    rintro T ⟨P, hp, hs⟩ U ht
    exact ⟨P, hp, fun _ hx => ht (hs hx)⟩
  directed := by
    rintro T ⟨P, hp, hs⟩ U ⟨Q, hq, ht⟩
    obtain ⟨V, hv, hvp, hvq⟩ := C.generic.directed P hp Q hq
    have hv₁ := (C.listing.send_le_iff (a := a) (z := z) i b V P).mpr hvp
    have hv₂ := (C.listing.send_le_iff (a := a) (z := z) i b V Q).mpr hvq
    exact ⟨C.listing.send a z i b V, ⟨V, hv, Set.Subset.rfl⟩,
      fun _ hx => hs (hv₁ hx), fun _ hx => ht (hv₂ hx)⟩
  meets := by
    intro D hc hd _
    obtain ⟨T, ht, U, hu, hm⟩ := C.generic.meets _ (C.pulls i b D hc)
      (C.listing.geometry.pull_dense (a := a) (z := z) i b hd)
      (pullTrees_open (S := B.sampleStage a z) (B.imageAt i b) D)
    refine ⟨U, ⟨T, ht, ?_⟩, hu⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hm hx

theorem push_mem_iff (i : ι) (b : Bool) (T : SampleTree B a z) :
    T ∈ C.push i b C.base ↔ B.imageAt i b z ∈ T.val :=
  C.mem_iff (C.push_generic i b) (C.push_through i b) T

/-- Abstract replacement for the generated extension. This closure
only concerns sets of conditions. Its interpretation by actual forcing
extensions is an additional semantic obligation. -/
def hull (H : Set (SampleTree B a z)) : Set (Set (SampleTree B a z)) :=
  {K | ∀ M : Set (SampleTree B a z) → Prop,
    (∀ i b F, M F → M (C.push i b F)) →
    (∀ i b F, M F → M (C.pull i b F)) → M H → M K}

/-- The same sets are generated by the two filters under the indicated
operations. This is the algebraic part of equation (20). -/
theorem hull_push (i : ι) (b : Bool) :
    C.hull (C.push i b C.base) = C.hull C.base := by
  apply Set.ext
  intro K
  constructor
  · intro hk M hf hg hm
    exact hk M hf hg (hf i b C.base hm)
  · intro hk M hf hg hm
    have he := hg i b _ hm
    rw [C.pull_push i b] at he
    exact hk M hf hg he

end Coordinate

/-- A family of relative worlds ordered by inclusion. All worlds have the
same ground operations on tree codes. The extension generated by a set
of conditions is least among the worlds containing that set. -/
structure ExtensionSystem (C : Coordinate B a z) (World : Type v) [PartialOrder World] where
  contains : World → Set (SampleTree B a z) → Prop
  generated : Set (SampleTree B a z) → World
  own : ∀ F, contains (generated F) F
  least : ∀ F W, contains W F → generated F ≤ W
  pushClosed : ∀ W i b F, contains W F → contains W (C.push i b F)
  pullClosed : ∀ W i b F, contains W F → contains W (C.pull i b F)

namespace ExtensionSystem

variable {C : Coordinate B a z} {World : Type v} [PartialOrder World]
    (A : ExtensionSystem C World)

theorem generated_le {F G : Set (SampleTree B a z)} (h : F ∈ C.hull G) :
    A.generated F ≤ A.generated G := by
  apply A.least
  exact h (A.contains (A.generated G)) (A.pushClosed _) (A.pullClosed _) (A.own G)

theorem generated_eq {F G : Set (SampleTree B a z)} (he : C.hull F = C.hull G) :
    A.generated F = A.generated G := by
  apply le_antisymm
  · apply A.generated_le
    rw [← he]
    exact fun _ _ _ hf => hf
  · apply A.generated_le
    rw [he]
    exact fun _ _ _ hg => hg

/-- The two generated worlds coincide, by mutual recovery. -/
theorem generated_push (i : ι) (b : Bool) :
    A.generated (C.push i b C.base) = A.generated C.base :=
  A.generated_eq (C.hull_push i b)

end ExtensionSystem
end
end RoyalCourtWOB.ProductModel
