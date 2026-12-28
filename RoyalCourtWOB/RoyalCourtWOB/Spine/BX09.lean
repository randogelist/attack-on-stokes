import RoyalCourtWOB.Spine.BX08
import RoyalCourtWOB.Spine.TapeWorld

/-!
BX09. Apply the truth lemma on an isolated coordinate to the formula
evaluating a finite recipe. No family of subsets of omega is assumed
to live in the complementary extension. This derivation does not use
the tail forcing interface or the positive tower theorem.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified TreeBook
set_option autoImplicit false
noncomputable section

universe u v w
variable {ι : Type u} [LinearOrder ι]
    {B : TreeBook ι} {a z : Vertex} {E : Atoms} {t : Recipe}

/-- Semantic inputs for one formula. The value in a generic extension is
indexed by its generated filter hull. Realizing this indexing and the
truth lemma for old Sacks forcing remains part of the forcing model.
Only the original extension is calibrated to the displayed language. -/
structure QueryLaw (C : Coordinate B a z) (E : Atoms) (t : Recipe) where
  forces : SampleTree B a z → Prop
  evaluate : Set (Set (SampleTree B a z)) → Vertex → Prop
  actual : ∀ y, evaluate (C.hull C.base) y ↔ t.query E (pairVertex a y)
  truth : ∀ H : Set (SampleTree B a z),
    GenericOn (S := B.sampleStage a z) C.coded H →
    ∀ y : Vertex, (∀ T ∈ H, y ∈ T.val) →
      (evaluate (C.hull H) y ↔ ∃ T ∈ H, forces T)

namespace QueryLaw

variable {C : Coordinate B a z} (K : QueryLaw C E t)

/-- A formula evaluated in the least relative extension factors through
the filter hull. This constructor needs its truth lemma in the ordinary
world-indexed form only. -/
def of_extensions {World : Type v} [PartialOrder World]
    (A : ExtensionSystem C World) (forces : SampleTree B a z → Prop)
    (value : World → Vertex → Prop)
    (calibrate : ∀ y, value (A.generated C.base) y ↔ t.query E (pairVertex a y))
    (lemmaAt : ∀ H : Set (SampleTree B a z),
      GenericOn (S := B.sampleStage a z) C.coded H →
      ∀ y : Vertex, (∀ T ∈ H, y ∈ T.val) →
        (value (A.generated H) y ↔ ∃ T ∈ H, forces T)) :
    QueryLaw C E t := by
  let ev := fun (Y : Set (Set (SampleTree B a z))) (y : Vertex) =>
    ∃ F, C.hull F = Y ∧ value (A.generated F) y
  have he (H : Set (SampleTree B a z)) (y : Vertex) :
      ev (C.hull H) y ↔ value (A.generated H) y := by
    constructor
    · rintro ⟨F, hf, hv⟩
      rw [← A.generated_eq hf]
      exact hv
    · exact fun h => ⟨H, rfl, h⟩
  exact ⟨forces, ev, fun y => (he C.base y).trans (calibrate y),
    fun H hg y hy => (he H y).trans (lemmaAt H hg y hy)⟩

/-- Every designated image can replace the original branch. The forcing
predicate for the recipe stays fixed throughout the replacement. -/
theorem at_sample (y : Vertex) (hy : (B.sampleStage a z).generic y) :
    t.query E (pairVertex a y) ↔
      ∃ T : SampleTree B a z, y ∈ T.val ∧ K.forces T := by
  obtain ⟨i, b, rfl⟩ := hy
  have hh := K.truth _ (C.push_generic i b) _ (C.push_through i b)
  rw [C.hull_push i b] at hh
  refine ((K.actual _).symm.trans hh).trans ?_
  constructor
  · rintro ⟨T, ht, hf⟩
    exact ⟨T, (C.push_mem_iff i b T).mp ht, hf⟩
  · rintro ⟨T, ht, hf⟩
    exact ⟨T, (C.push_mem_iff i b T).mpr ht, hf⟩

include K in
/-- Refine inside the requested tree while retaining the actual positive
sample. A second sample in the smaller tree sees the same forcing test. -/
theorem branch_open :
    (B.sampleStage a z).BranchOpen (fun y => t.query E (pairVertex a y)) := by
  intro T ht y hy hg hp
  obtain ⟨U, hu, hf⟩ := (K.at_sample y hg).mp hp
  obtain ⟨V, hv, hvt, hvu⟩ := C.transport.directed y hg ⟨T, ht⟩ U hy hu
  refine ⟨V.val, V.property, hvt, hv, ?_⟩
  intro w hw hgw
  exact (K.at_sample w hgw).mpr ⟨U, hvu hw, hf⟩

end QueryLaw

/-- A single fresh coordinate for each finite recipe suffices. -/
def FreshReadings (B : TreeBook ι) (E : Atoms) : Prop :=
  ∀ t : Recipe, ∃ a z, ∃ C : Coordinate B a z, Nonempty (QueryLaw C E t)

/-- The only required support bound concerns the real leaves of the
recipe. The independent index argument also supplies a fixed zero fiber. -/
theorem fresh_of_world {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {P : DigitOrder Q N} {W : TapeWorld old P}
    (start : OldIndex old)
    (h : ∀ (j : OldIndex old) (t : Recipe), W.AvailableAt t.inputs j →
      ∃ C : Coordinate B (fun _ => false) (W.branch j), Nonempty (QueryLaw C E t)) :
    FreshReadings B E := by
  intro t
  obtain ⟨j, _, hj⟩ := W.finite_cut t.inputs start
  exact ⟨fun _ => false, W.branch j, h j t hj⟩

/-- Equation (22) for the very same hierarchy and the constant book.
This is the direct route from the query truth lemma to SampleReads. -/
theorem sampleReads_of_fresh (h : FreshReadings B E) :
    SampleReads (model E) (fun _ => B) := by
  intro U hu _
  obtain ⟨t, ht⟩ := query_recipe hu
  obtain ⟨a, z, C, ⟨K⟩⟩ := h t
  refine ⟨a, z, ⟨Set.univ, C.listing.full⟩, ?_⟩
  rw [← ht]
  exact K.branch_open

end
end RoyalCourtWOB.ProductModel
