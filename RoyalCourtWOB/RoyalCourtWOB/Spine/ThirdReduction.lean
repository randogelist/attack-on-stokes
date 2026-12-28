import RoyalCourtWOB.Spine.SecondReduction
import RoyalCourtWOB.Spine.History
import RoyalCourtWOB.Spine.Pullback
import RoyalCourtWOB.Spine.NumericRoute
import RoyalCourtWOB.Spine.ParamCapture

/-!
PreLean r3 for the last implication in Tachtsis section 6(1).
The negative argument is internal to the designated class. The digit
interpretation, the graph presentation and the class remain parameters.
-/
namespace RoyalCourtWOB

open Codes

set_option autoImplicit false

universe u v w z v' w'

variable {M : Z → Prop} {κ : Type u} [LinearOrder κ]
    {Q : Type v} {N : Type w} {A : Agenda κ Q N} {P : DigitOrder Q N}
    {old : Family} {r : BaseRel} {G : DigitInterpretation P} {L : InitialListings κ}
    {F : Vertex → Graph} {active : Charts → Prop} {ι : Type z} [LinearOrder ι]
    {R : Type v'} {K : Type w'} {S : DigitOrder R K}

/-- The two displayed families are the upward closure of the actual
range of the scheduled tower and the obstructed filter of graph demands. -/
theorem TACHTSIS_WOB_R3_WITNESS (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L) (thin : P.Thinning old)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    (layers : TableLayers F active ι) (params : ParamCapture M active) :
    let B := levelBase (A.levels P old r)
    let U := generated B
    M (familyCode U) ∧ M (familyCode B) ∧ M (orderCode B r) ∧
    Ultra U ∧ Free U ∧ IsBase B U ∧ OrdersBase B r ∧
    Obstruction M (familyCode (edgeFilter (fiberGraph F))) := by
  obtain ⟨ho, hb, hd⟩ := (pos.schedule thin).level_properties
  exact ⟨base.projection.generated_mem pos.range_mem, pos.range_mem, pos.order_mem,
    ultra_generated hb hd, free_generated hb.infinite, isBase_generated _, ho,
    obstruction_of_localReads base.shared (base.projection.filter_mem graph_mem)
      layers.fibers params.localReads⟩

/-- This route takes only the single-name thinning principle on the
target order. It does not assume survival of any chosen ultrafilter. -/
theorem TACHTSIS_WOB_R3_REDUCTION (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L) (thin : P.Thinning old)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    (layers : TableLayers F active ι) (params : ParamCapture M active) :
    ObjectWob M ∧ ¬ ObjectBPI M := by
  obtain ⟨hm, hb, hr, hu, hf, hbase, ho, hobs⟩ :=
    TACHTSIS_WOB_R3_WITNESS base pos thin graph_mem layers params
  let B := levelBase (A.levels P old r)
  have hw : UFWob (house M) :=
    ⟨generated B, B, r, hm, hb, hr, hu, hf, hbase, ho⟩
  exact ⟨wob_to_objects hw, obstruction_not_bpi hobs⟩

/-- Use a source order with level colorings and an explicit continuous
reading and preimage hypothesis for the target order. -/
theorem TACHTSIS_WOB_R3_FRONTS (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L)
    (fronts : S.HasFronts old) (transfer : ReadableFrom P S)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    (layers : TableLayers F active ι) (params : ParamCapture M active) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  TACHTSIS_WOB_R3_REDUCTION base pos
    (transfer.thinning (DigitOrder.thinning_of_fronts fronts)) graph_mem layers params

/-- The arithmetic route keeps the indexing of the layers separate
from the request order. Each layer has its own countable listing. -/
theorem TACHTSIS_WOB_R3_NUMERIC (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L)
    (fronts : S.HasFronts old) (transfer : ReadableFrom P S)
    (graph_mem : M (familyCode (graphFamily (fiberGraph F))))
    {J : InitialListings ι} (layers : NumericLayers F active J)
    (params : ParamCapture M active) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  TACHTSIS_WOB_R3_FRONTS base pos fronts transfer graph_mem
    ((numericLayers_iff F active J).mp layers) params

end RoyalCourtWOB
