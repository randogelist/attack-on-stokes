import RoyalCourtWOB.Spine.Ranked
import RoyalCourtWOB.Spine.Cones
import RoyalCourtWOB.Spine.Preservation
import RoyalCourtWOB.Spine.WellOrder

/-!
The forcing and constructibility inputs are hypotheses. In particular
there is no premise asserting that a graph cannot be colored, that a
filter cannot be extended, or that BPI fails in the class.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

def Blocked (M : House) (F : Family) : Prop :=
  M.family F ∧ Proper F ∧ ∀ U, M.family U → Ultra U → ¬ ExtendsFamily F U

theorem blocked_filter {M : House} {G : Graph} {stages : Stage → Prop}
    (fin : FiniteCuts G) (cl : TraceClosed M G)
    (cap : Captured M stages) (tr : ∀ S, stages S → Transport S)
    (matching : ∀ S, stages S → MatchBelow S G) :
    Blocked M (edgeFilter G) := by
  refine ⟨cl.filter_mem, edgeFilter_proper fin, ?_⟩
  intro U hU hu he
  exact no_internal_coloring cap tr matching
    ⟨readColor U, cl.read_mem U hU, color_of_extension hu he⟩

theorem blocked_not_bpi {M : House} {F : Family} (b : Blocked M F) :
    ¬ BPIOmega M := by
  intro h
  obtain ⟨U, hU, hu, he⟩ := h F b.1 b.2.1
  exact b.2.2 U hU hu he

namespace Codes

noncomputable section

def Obstruction (M : Z → Prop) (F : Z) : Prop :=
  M F ∧ ObjectFilter M F ∧ ∀ U, M U → ObjectUltra M U → ¬ F ⊆ U

theorem obstruction_of_blocked {M : Z → Prop} {F : Family}
    (ctx : SharedReals M) (b : Blocked (house M) F) :
    Obstruction M (familyCode F) := by
  refine ⟨b.1, encode_filter b.2.1, ?_⟩
  intro U hU hu he
  have hm : (house M).family (readFamily U) := by
    change M (familyCode (readFamily U))
    rw [code_read hu.typed]
    exact hU
  apply b.2.2 (readFamily U) hm (decode_ultra ctx hu)
  intro s hs
  exact he (mem_coded_iff.mpr hs)

theorem obstruction_not_bpi {M : Z → Prop} {F : Z} (h : Obstruction M F) :
    ¬ ObjectBPI M := by
  intro bpi
  obtain ⟨U, hU, hu, he⟩ := bpi F h.1 h.2.1
  exact h.2.2 U hU hu he

/-- All positive input is about the old Boolean algebra, its order, the
preservation of its decisions, and membership of the displayed codes. -/
structure GroundData (M : Z → Prop) (old B : Family) (r : BaseRel) : Prop where
  old_ultra : FreeTraceUltra old B
  order : OrdersBase B r
  preserved : PreservesTrace old B
  base_mem : M (familyCode B)
  order_mem : M (orderCode B r)
  generated_mem : M (familyCode (generated B))

theorem GroundData.positive {M : Z → Prop} {old B : Family} {r : BaseRel}
    (d : GroundData M old B r) : ObjectWob M := by
  have p : PreservedBase (house M) :=
    preservedBase_of_trace (M := house M) (old := old) (B := B) (r := r)
      d.base_mem d.order_mem d.generated_mem d.order d.old_ultra d.preserved
  exact wob_to_objects (ufWob_of_preserved p)

/-- The graph and forcing obligations are separate from the ground base. -/
structure MatchingData (M : Z → Prop) (G : Graph) (stages : Stage → Prop)
    {ι : Type u} [LinearOrder ι] (rank : Edge → ι) : Prop where
  ranked : RankedMatching G rank
  transport : ∀ S, stages S → Transport S
  matching : ∀ S, stages S → MatchBelow S G
  captures : Captured (house M) stages
  filter_mem : M (familyCode (edgeFilter G))
  read_mem : ∀ U, M (familyCode U) → M (colorCode (readColor U))

theorem MatchingData.negative {M : Z → Prop} {G : Graph} {stages : Stage → Prop}
    {ι : Type u} [LinearOrder ι] {rank : Edge → ι}
    (d : MatchingData M G stages rank) (ctx : SharedReals M) :
    Obstruction M (familyCode (edgeFilter G)) := by
  have cl : TraceClosed (house M) G := ⟨d.filter_mem, d.read_mem⟩
  exact obstruction_of_blocked ctx (blocked_filter (finiteCuts_of_ranked d.ranked)
    cl d.captures d.transport d.matching)

end
end Codes
end RoyalCourtWOB
