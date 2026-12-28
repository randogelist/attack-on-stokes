import RoyalCourtWOB.Spine.FirstReduction
import RoyalCourtWOB.Spine.Splitting
import RoyalCourtWOB.Spine.Localized

/-!
Royal Court WOB, PreLean r2. Tachtsis section 6(1), last clause.
The existence of a model realizing the inputs remains open here.
All witnesses and obstructions refer to the same class predicate M.
-/
namespace RoyalCourtWOB

open Codes

set_option autoImplicit false

universe u v

variable {M : Z → Prop} {old : Family} {ground : Family → Prop} {r : BaseRel}
    {κ : Type u} [LinearOrder κ] {T : κ → Set ℕ}
    {F : Vertex → Graph} {active : Charts → Prop} {ι : Type v} [LinearOrder ι]

/-- The particular lifted family has the P-point property for arbitrary
ambient sequences. Its base and restricted order have codes in M. -/
theorem TACHTSIS_WOB_R2_WITNESS (base : InnerFragment M)
    (pos : GroundTower M old ground T r) (neg : LayerPresentation M F active ι) :
    let B := towerFamily old T
    let U := generated B
    M (familyCode U) ∧ M (familyCode B) ∧ M (orderCode B r) ∧
    Ultra U ∧ Free U ∧ TracePPoint U ∧ IsBase B U ∧ OrdersBase B r ∧
    Obstruction M (familyCode (edgeFilter (fiberGraph F))) := by
  obtain ⟨hm, hu, hf, hp⟩ := pos.lift base.projection
  exact ⟨hm, pos.base_mem, pos.order_mem, hu, hf, hp, isBase_generated _,
    ordersBase_towerFamily T pos.order, neg.obstruction base⟩

/-- A direct route if the forcing argument is supplied as local readings
of the positive membership query, without any names or tail vocabulary. -/
theorem TACHTSIS_WOB_R2_LOCAL (base : InnerFragment M)
    (pos : GroundTower M old ground T r)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    (layers : FiberLayers F active ι) (reading : LocalReads M active) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  ⟨(pos.data base.projection).positive,
    obstruction_not_bpi (obstruction_of_localReads base.shared
      (base.projection.filter_mem graph_mem) layers reading)⟩

/-- Conditional reduction from the shared class, tower and fiber inputs. -/
theorem TACHTSIS_WOB_R2_REDUCTION (base : InnerFragment M)
    (pos : GroundTower M old ground T r) (neg : LayerPresentation M F active ι) :
    ObjectWob M ∧ ¬ ObjectBPI M := by
  obtain ⟨hm, hb, hr, hu, hf, _, hbase, ho, hobs⟩ :=
    TACHTSIS_WOB_R2_WITNESS base pos neg
  have hw : UFWob (house M) :=
    ⟨generated (towerFamily old T), towerFamily old T, r, hm, hb, hr, hu, hf, hbase, ho⟩
  exact ⟨wob_to_objects hw, obstruction_not_bpi hobs⟩

/-- For the WOB conclusion alone it suffices to rule out one simultaneous
splitter of this tower. No countable-stage bound is needed on this route. -/
theorem TACHTSIS_WOB_R2_NO_SPLIT (base : InnerFragment M)
    (pos : TowerCodes M old T r) (survives : ¬ ∃ t, SplitsTower T t)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    (layers : FiberLayers F active ι) (reading : LocalReads M active) :
    ObjectWob M ∧ ¬ ObjectBPI M := by
  have hd := decisions_of_no_split pos.tower pos.tails survives
  have hp := pos.of_decisions base.projection hd
  exact ⟨hp.positive, obstruction_not_bpi (obstruction_of_localReads base.shared
    (base.projection.filter_mem graph_mem) layers reading)⟩

end RoyalCourtWOB
