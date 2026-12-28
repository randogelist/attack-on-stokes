import RoyalCourtWOB.Spine.Orbits
import RoyalCourtWOB.Spine.Table

/-!
The bit in the negative argument can be read directly from an internal
ultrafilter. No choice of a representation for all colors at once is used.
-/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

universe u

/-- Only the membership queries U(positiveTests v) are used. -/
def LocalReads (M : Z → Prop) (active : Charts → Prop) : Prop :=
  ∀ U, M (familyCode U) → Ultra U →
    ∃ D, active D ∧ (∃ T, D.tree T) ∧
      D.stage.BranchOpen (fun y => readColor U (D.stage.point y))

structure LayerPresentation (M : Z → Prop) (F : Vertex → Graph)
    (active : Charts → Prop) (ι : Type u) [LinearOrder ι] : Prop where
  graph_mem : M (familyCode (graphFamily (fiberGraph F)))
  layers : FiberLayers F active ι
  support : ∀ U, M (familyCode U) → Ultra U →
    ∃ D, active D ∧ Nonempty (TailSupport D.stage (readColor U))

variable {M : Z → Prop} {F : Vertex → Graph} {active : Charts → Prop}
    {ι : Type u} [LinearOrder ι]

theorem LayerPresentation.of_twoStep
    (cl : ProjectionClosed M) (hg : M (familyCode (graphFamily (fiberGraph F))))
    (layers : FiberLayers F active ι)
    (capture : ∀ c, M (colorCode c) →
      ∃ D, active D ∧ Nonempty (TwoStep D.stage c)) :
    LayerPresentation M F active ι := by
  refine ⟨hg, layers, ?_⟩
  intro U hu _
  obtain ⟨D, hd, ⟨R⟩⟩ := capture (readColor U) (cl.read_mem hu)
  exact ⟨D, hd, ⟨R.support⟩⟩

theorem LayerPresentation.localReads (d : LayerPresentation M F active ι) :
    LocalReads M active := by
  intro U hu hU
  obtain ⟨D, hd, ⟨R⟩⟩ := d.support U hu hU
  exact ⟨D, hd, R.startTree, R.open_color⟩

/-- Even the tail presentation can be omitted if the indicated membership
queries have local positive witnesses on the branch orbits. -/
theorem obstruction_of_localReads (ctx : SharedReals M)
    (hm : M (familyCode (edgeFilter (fiberGraph F))))
    (layers : FiberLayers F active ι) (reading : LocalReads M active) :
    Obstruction M (familyCode (edgeFilter (fiberGraph F))) := by
  apply obstruction_of_blocked ctx
  refine ⟨hm, edgeFilter_proper layers.finite, ?_⟩
  intro U hU hu he
  obtain ⟨D, hd, ht, ho⟩ := reading U hU hu
  obtain ⟨e, hg, same⟩ := edge_of_open_color (c := readColor U)
    D.transport (layers.matching hd) ht ho
  exact color_of_extension hu he e hg same

theorem LayerPresentation.obstruction (d : LayerPresentation M F active ι)
    (base : InnerFragment M) : Obstruction M (familyCode (edgeFilter (fiberGraph F))) :=
  obstruction_of_localReads base.shared (base.projection.filter_mem d.graph_mem)
    d.layers d.localReads

end
end RoyalCourtWOB.Codes
