import RoyalCourtWOB.Spine.Book
import RoyalCourtWOB.Spine.ParamCapture

/-!
For each listed tree we use two explicit images of a single input z.
All semantic assumptions concern this specified collection of branches.
-/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

universe u

namespace TreeBook

variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

def imageAt (i : ι) (b : Bool) : Vertex → Vertex :=
  CantorSplit.leg (B.copyAt i) b

theorem image_inside (i : ι) (b : Bool) (z : Vertex) :
    B.imageAt i b z ∈ Set.range (B.embed i) :=
  (B.copy_spec i).2.2.1 ⟨CantorSplit.prepend b z, rfl⟩

theorem image_embedding (i : ι) (b : Bool) :
    Continuous (B.imageAt i b) ∧ Function.Injective (B.imageAt i b) :=
  ⟨(B.copy_spec i).1.comp (CantorSplit.continuous_prepend b),
    CantorSplit.leg_inj (B.copy_spec i).2.1 b⟩

theorem image_cone (i : ι) (b : Bool) :
    CantorCone Set.univ (Set.range (B.imageAt i b)) (B.imageAt i b) := by
  obtain ⟨hc,hi⟩ := B.image_embedding i b
  have h := CantorSplit.cone continuous_id hc Function.injective_id hi
  have he : CantorSplit.send id (B.imageAt i b) = B.imageAt i b :=
    funext (fun x => CantorSplit.send_apply Function.injective_id _ x)
  rw [he, Set.range_id] at h
  exact h

theorem disjoint_images (i : ι) :
    Disjoint (Set.range (B.imageAt i false)) (Set.range (B.imageAt i true)) :=
  CantorSplit.leg_disjoint (B.copy_spec i).2.1

theorem matched_image (i : ι) (z : Vertex) :
    B.unionGraph (B.imageAt i false z, B.imageAt i true z) := by
  refine ⟨i, ?_⟩
  change (B.built i).edge (B.imageAt i false z, B.imageAt i true z)
  rw [B.built_eq]
  exact CantorSplit.layer_hits (B.copy_spec i).2.1 z

def sampleStage (a z : Vertex) : Stage where
  code := a
  tree T := ∃ i, Set.range (B.embed i) = T
  generic y := ∃ i b, B.imageAt i b z = y
  cone := CantorCone

end TreeBook

variable {ι : Type u} [LinearOrder ι]

def bookGraph (books : Vertex → TreeBook ι) : Graph :=
  fiberGraph (fun a => (books a).unionGraph)

theorem book_cuts (books : Vertex → TreeBook ι) : FiniteCuts (bookGraph books) :=
  finiteCuts_fiberGraph (fun a => (books a).cuts)

theorem sampled_pair (books : Vertex → TreeBook ι) (a z : Vertex) (T : Set Vertex)
    (ht : ((books a).sampleStage a z).tree T) :
    ∃ x ∈ T, ∃ y ∈ T, ((books a).sampleStage a z).generic x ∧
      ((books a).sampleStage a z).generic y ∧
      bookGraph books (pairVertex a x, pairVertex a y) := by
  obtain ⟨i, rfl⟩ := ht
  let B := books a
  refine ⟨B.imageAt i false z, B.image_inside i false z,
    B.imageAt i true z, B.image_inside i true z, ⟨i,false,rfl⟩, ⟨i,true,rfl⟩, ?_⟩
  exact (fiberGraph_pair (fun t => (books t).unionGraph) a _ _).mpr (B.matched_image i z)

/-- A positive occurrence gives a smaller all-positive tree. Otherwise
the two selected points of the starting tree are both negative. -/
theorem sampled_conflict (books : Vertex → TreeBook ι) (a z : Vertex)
    (c : Vertex → Prop) (start : ∃ T, ((books a).sampleStage a z).tree T)
    (ho : ((books a).sampleStage a z).BranchOpen (fun x => c (pairVertex a x))) :
    ∃ e, bookGraph books e ∧ (c e.1 ↔ c e.2) := by
  obtain ⟨T, ht⟩ := start
  let S := (books a).sampleStage a z
  by_cases h : ∃ x ∈ T, S.generic x ∧ c (pairVertex a x)
  · obtain ⟨x, hx, hg, hp⟩ := h
    obtain ⟨U, hu, _, _, hpos⟩ := ho T ht x hx hg hp
    obtain ⟨v,hv,w,hw,hgv,hgw,he⟩ := sampled_pair books a z U hu
    exact ⟨(pairVertex a v,pairVertex a w), he,
      fun _ => hpos w hw hgw, fun _ => hpos v hv hgv⟩
  · obtain ⟨v,hv,w,hw,hgv,hgw,he⟩ := sampled_pair books a z T ht
    exact ⟨(pairVertex a v,pairVertex a w), he,
      fun hv' => (h ⟨v,hv,hgv,hv'⟩).elim, fun hw' => (h ⟨w,hw,hgw,hw'⟩).elim⟩

namespace Codes

/-- Only the positiveTests membership query needs to be represented. -/
def SampleReads (M : Z → Prop) (books : Vertex → TreeBook ι) : Prop :=
  ∀ U, M (familyCode U) → Ultra U → ∃ a z,
    (∃ T, ((books a).sampleStage a z).tree T) ∧
    ((books a).sampleStage a z).BranchOpen (fun x => readColor U (pairVertex a x))

def BookCapture (M : Z → Prop) (books : Vertex → TreeBook ι) : Prop :=
  ∃ (C : SupportClock) (eval : QueryLanguage), C.Bounded ∧
    (∀ U, M (familyCode U) → Ultra U →
      ∃ (k : ℕ) (os : List Ordinal.{0}) (xs : List Vertex),
        ∀ v, readColor U v ↔ eval k os xs (positiveTests v)) ∧
    ∀ i : C.Index, ∃ a z,
      ∀ (k : ℕ) (os : List Ordinal.{0}) (xs : List Vertex), C.Available xs i →
        Nonempty (QueryPresentation ((books a).sampleStage a z)
          (fun v => eval k os xs (positiveTests v)))

variable {M : Z → Prop} {books : Vertex → TreeBook ι}

theorem BookCapture.readings (h : BookCapture M books) : SampleReads M books := by
  obtain ⟨C,eval,hb,hcode,stage⟩ := h
  intro U hu hU
  obtain ⟨k,os,xs,he⟩ := hcode U hu hU
  obtain ⟨i,hi⟩ := C.common_cut hb xs
  obtain ⟨a,z,hp⟩ := stage i
  obtain ⟨Q⟩ := hp k os xs hi
  have hc : readColor U = (fun v => eval k os xs (positiveTests v)) :=
    funext (fun v => propext (he v))
  rw [hc]
  exact ⟨a,z,Q.support.startTree,Q.support.open_color⟩

theorem obstruction_of_samples (ctx : SharedReals M)
    (hm : M (familyCode (edgeFilter (bookGraph books)))) (readings : SampleReads M books) :
    Obstruction M (familyCode (edgeFilter (bookGraph books))) := by
  apply obstruction_of_blocked ctx
  refine ⟨hm, edgeFilter_proper (book_cuts books), ?_⟩
  intro U hU hu he
  obtain ⟨a,z,ht,ho⟩ := readings U hU hu
  obtain ⟨e,hg,same⟩ := sampled_conflict books a z (readColor U) ht ho
  exact color_of_extension hu he e hg same

end Codes
end
end RoyalCourtWOB
