import RoyalCourtWOB.Spine.ThirdReduction
import RoyalCourtWOB.Spine.SeedTest

/-!
PreLean r4. The graph and its numerical exclusions are constructed
from the listed Cantor embeddings. Existence of the intended inner
model with the required code and forcing interpretations remains open.
-/
namespace RoyalCourtWOB

open Codes
set_option autoImplicit false

universe u v w z v' w'

/-- The example has no model or forcing parameters. -/
theorem ROYAL_COURT_CYLINDER_EXAMPLE :
    ∃ G : Graph, FiniteCuts G ∧ Proper (edgeFilter G) ∧
      (∀ c : Vertex → Bool, Continuous c → ¬ ProperColor G (fun x => c x = true)) ∧
      ∀ U, Ultra U → ExtendsFamily (edgeFilter G) U → ¬ IsOpen {v | readColor U v} :=
  ⟨CylinderExample.book.unionGraph, CylinderExample.book.cuts,
    edgeFilter_proper CylinderExample.book.cuts, CylinderExample.no_continuous,
    fun _ hu he => CylinderExample.read_not_open hu he⟩

variable {ι : Type z} [LinearOrder ι]

/-- Tables at a fixed width can be reproduced by a finite sample.
The last clause uses all finite sample sizes with one common width. -/
theorem ROYAL_COURT_SEED_TEST (B : TreeBook ι) :
    FiniteRoute.Accurate B.built B.seedTables ∧
    (∀ i m d, FiniteRoute.widthOK B.enumeration B.seedTables i m d = true ↔
      ∀ n, FiniteRoute.widthOK B.enumeration (B.initialTable n) i m d = true) ∧
    (∀ i m, ∃ d, FiniteRoute.widthOK B.enumeration B.seedTables i m d = true) ∧
    ∀ i m, ∃ d, ∀ n,
      FiniteRoute.widthOK B.enumeration (B.initialTable n) i m d = true :=
  ⟨B.seeds_accurate, B.width_all_iff, B.seed_exclusion, B.uniform_width⟩

/-- At every listed body both images of each z belong to that body
and form an edge. Previous numerical exclusions are conclusions here. -/
theorem ROYAL_COURT_TREE_BOOK (B : TreeBook ι) :
    ClosedLayers B.built ∧ LayerFresh B.built ∧ FiniteCuts B.unionGraph ∧
    (∀ i, ∀ m : ℕ, ∃ d : ℕ, FiniteRoute.widthOK B.enumeration
      (FiniteRoute.projections B.built) i m d = true) ∧
    ∀ i z, B.imageAt i false z ∈ Set.range (B.embed i) ∧
      B.imageAt i true z ∈ Set.range (B.embed i) ∧
      B.unionGraph (B.imageAt i false z, B.imageAt i true z) :=
  ⟨B.all_closed, B.fresh, B.cuts, B.numeric_exclusion,
    fun i z => ⟨B.image_inside i false z, B.image_inside i true z, B.matched_image i z⟩⟩

variable {M : Z → Prop} {κ : Type u} [LinearOrder κ]
    {Q : Type v} {N : Type w} {A : Agenda κ Q N} {P : DigitOrder Q N}
    {old : Family} {r : BaseRel} {G : DigitInterpretation P} {L : InitialListings κ}
    {books : Vertex → TreeBook ι} {R : Type v'} {K : Type w'} {S : DigitOrder R K}

/-- Shortest route if edge filter membership and local readings are available. -/
theorem TACHTSIS_WOB_R4_LOCAL (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L) (thin : P.Thinning old)
    (hm : M (familyCode (edgeFilter (bookGraph books)))) (reads : SampleReads M books) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  ⟨pos.positive base.projection thin,
    obstruction_not_bpi (obstruction_of_samples base.shared hm reads)⟩

theorem TACHTSIS_WOB_R4_WITNESS (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L) (thin : P.Thinning old)
    (codes : M (familyCode (layerCatalog books))) (queries : BookCapture M books) :
    let B := levelBase (A.levels P old r)
    let U := generated B
    M (familyCode U) ∧ M (familyCode B) ∧ M (orderCode B r) ∧
    Ultra U ∧ Free U ∧ IsBase B U ∧ OrdersBase B r ∧
    Obstruction M (familyCode (edgeFilter (bookGraph books))) := by
  obtain ⟨ho, hb, hd⟩ := (pos.schedule thin).level_properties
  exact ⟨base.projection.generated_mem pos.range_mem, pos.range_mem, pos.order_mem,
    ultra_generated hb hd, free_generated hb.infinite, isBase_generated _, ho,
    obstruction_of_samples base.shared (class_edgeFilter books base.projection codes)
      queries.readings⟩

theorem TACHTSIS_WOB_R4_REDUCTION (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L) (thin : P.Thinning old)
    (codes : M (familyCode (layerCatalog books))) (queries : BookCapture M books) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  TACHTSIS_WOB_R4_LOCAL base pos thin (class_edgeFilter books base.projection codes)
    queries.readings

theorem TACHTSIS_WOB_R4_FRONTS (base : InnerFragment M)
    (pos : AgendaModel M A P old r G L)
    (fronts : S.HasFronts old) (transfer : ReadableFrom P S)
    (codes : M (familyCode (layerCatalog books))) (queries : BookCapture M books) :
    ObjectWob M ∧ ¬ ObjectBPI M :=
  TACHTSIS_WOB_R4_REDUCTION base pos (transfer.thinning
    (DigitOrder.thinning_of_fronts fronts)) codes queries

end RoyalCourtWOB
