import RoyalCourtWOB.Spine.ClosedCodes
import RoyalCourtWOB.Spine.SampledStage

/-! The class only needs the family of real codes for individual
closed layers, without a prior assumption that their union belongs to it. -/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

universe u

variable {ι : Type u} [LinearOrder ι] (books : Vertex → TreeBook ι)

theorem unpack_continuous : Continuous unpackEdge := by
  have he : Continuous (fun x : Vertex => fun n : ℕ => x (2*n)) :=
    continuous_pi (fun n => continuous_apply (2*n))
  have ho : Continuous (fun x : Vertex => fun n : ℕ => x (2*n+1)) :=
    continuous_pi (fun n => continuous_apply (2*n+1))
  exact he.prodMk ho

theorem fiberEdge_continuous : Continuous fiberEdge := by
  have h : Continuous fiberArg := unpack_continuous.snd
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

def layerBody (a : Vertex) (i : ι) : Set Vertex :=
  {z | fiberKey (unpackEdge z).1 = a ∧ fiberKey (unpackEdge z).2 = a ∧
    ((books a).built i).edge (fiberEdge (unpackEdge z))}

theorem layerBody_closed (a : Vertex) (i : ι) : IsClosed (layerBody books a i) := by
  have h : Continuous fiberKey := unpack_continuous.fst
  have h₁ : IsClosed {z | fiberKey (unpackEdge z).1 = a} :=
    isClosed_eq (h.comp unpack_continuous.fst) continuous_const
  have h₂ : IsClosed {z | fiberKey (unpackEdge z).2 = a} :=
    isClosed_eq (h.comp unpack_continuous.snd) continuous_const
  exact h₁.inter (h₂.inter (((books a).all_closed i).preimage
    (fiberEdge_continuous.comp unpack_continuous)))

def layerCollection : Set Vertex → Prop :=
  fun T => ∃ a i, layerBody books a i = T

def layerCatalog : Family := catalog (layerCollection books)

theorem project_layers :
    projectFamily (layerCatalog books) cylinderTest = graphFamily (bookGraph books) := by
  have hc : ∀ T, layerCollection books T → IsClosed T := by
    rintro _ ⟨a,i,rfl⟩
    exact layerBody_closed books a i
  unfold layerCatalog
  rw [project_catalog (layerCollection books) hc]
  funext s
  apply propext
  let e := unpackEdge (wordOf s)
  change (∃ T, layerCollection books T ∧ wordOf s ∈ T) ↔
    fiberKey e.1 = fiberKey e.2 ∧
      ∃ i, ((books (fiberKey e.1)).built i).edge (fiberEdge e)
  constructor
  · rintro ⟨T, ⟨a,i,rfl⟩, h⟩
    have ha : fiberKey e.1 = a := h.1
    refine ⟨ha.trans h.2.1.symm, i, ?_⟩
    rw [ha]
    exact h.2.2
  · rintro ⟨he,i,hi⟩
    exact ⟨layerBody books (fiberKey e.1) i, ⟨_,i,rfl⟩, rfl, he.symm, hi⟩

theorem class_graph {M : Z → Prop} (h : ProjectionClosed M)
    (codes : M (familyCode (layerCatalog books))) :
    M (familyCode (graphFamily (bookGraph books))) := by
  rw [← project_layers books]
  exact h _ _ codes cylinder_window

theorem class_edgeFilter {M : Z → Prop} (h : ProjectionClosed M)
    (codes : M (familyCode (layerCatalog books))) :
    M (familyCode (edgeFilter (bookGraph books))) :=
  h.filter_mem (class_graph books h codes)

end
end RoyalCourtWOB.Codes
