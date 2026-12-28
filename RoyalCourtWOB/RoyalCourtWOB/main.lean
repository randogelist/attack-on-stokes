import RoyalCourtWOB.Spine.FourthReduction
import RoyalCourtWOB.Spine.PerRecipe
import RoyalCourtWOB.Spine.MapTraces

/-!
PreLean r5. The hierarchy, reflection argument and code operations
are separated from the existence of forcing data. This file does not
assert existence of that data or identify the hierarchy with L(ℝ).
-/
namespace RoyalCourtWOB

open Codes Codes.Ramified
set_option autoImplicit false

universe u v w v' w'

theorem ROYAL_COURT_REFLECTION (E : Atoms) (e : List Z) (h : Inside (model E) e) :
    ∃ S : Z, ZFSet.IsTransitive S ∧ SharedReals (domain S) ∧
      ZFLaws E (domain S) ∧ Inside (domain S) e ∧ ∀ x ∈ S, model E x :=
  set_with_parameters h

variable {ι : Type u} [LinearOrder ι]

theorem ROYAL_COURT_SAMPLE_DECODING (B : TreeBook ι) (i : ι) (b : Bool)
    (tr : ℕ → Vertex) (ht : ∀ m, tr m = B.imageAt i b (TreeBook.seedAt m)) (z : Vertex) :
    let k := seedDigits (fun m => pairVertex (TreeBook.seedAt m) (tr m))
    TreeBook.decodedBits k false z = vertexCode (B.imageAt i b z) ∧
    TreeBook.decodedBits k true (B.imageAt i b z) = vertexCode z :=
  B.decode_from_trace i b tr ht z

variable {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {R : RequestCodes old Q N} {P : DigitOrder Q N}
    {L : InitialListings (OldIndex old)} {W : TapeWorld old P}
    {books : Vertex → TreeBook ι}

theorem ROYAL_COURT_INTERNAL_CODES (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (books : Vertex → TreeBook ι) :
    let D := fixedData R P books
    let B := levelBase (R.agenda.levels P old (oldOrder old))
    InnerFragment D.universeClass ∧ D.universeClass (familyCode B) ∧
    D.universeClass (orderCode B (oldOrder old)) ∧
    D.universeClass (familyCode (layerCatalog books)) ∧
    D.universeClass (familyCode (edgeFilter (bookGraph books))) := by
  let D := fixedData R P books
  have hb := D.range_internal (R.agenda.levels P old (oldOrder old)) rfl
  exact ⟨D.fragment,hb,D.restricted_order _ hb,internal_layers books R P,
    internal_filter books R P⟩

/-- Only the positive side needs the digit thinning input. -/
theorem TACHTSIS_WOB_R5_POSITIVE (books : Vertex → TreeBook ι)
    (ground : GroundRules R P W.interpretation L) (thin : P.Thinning old) :
    ObjectWob (fixedData R P books).universeClass :=
  (internal_agenda books ground).positive (fixedData R P books).fragment.projection thin

/-- No digit thinning or prior ultrafilter is used on the negative side. -/
theorem TACHTSIS_WOB_R5_NEGATIVE
    (cuts : CofinalCuts W L books (fixedData R P books).lang) :
    Obstruction (fixedData R P books).universeClass
      (familyCode (edgeFilter (bookGraph books))) := by
  obtain ⟨start⟩ := starting_index R W
  exact obstruction_of_samples (fixedData R P books).fragment.shared
    (internal_filter books R P) (cuts.readings start)

theorem TACHTSIS_WOB_R5_CLASS (ground : GroundRules R P W.interpretation L)
    (thin : P.Thinning old) (cuts : CofinalCuts W L books (fixedData R P books).lang) :
    let D := fixedData R P books
    ZFLaws D.lang D.universeClass ∧ ObjectWob D.universeClass ∧ ¬ ObjectBPI D.universeClass :=
  ⟨model_laws _, TACHTSIS_WOB_R5_POSITIVE books ground thin,
    obstruction_not_bpi (TACHTSIS_WOB_R5_NEGATIVE cuts)⟩

/-- The conclusion concerns one set, with the same witnesses and all
ambient reals. The source of the ground, reading and cut data remains
an external problem. -/
theorem TACHTSIS_WOB_R5_REDUCTION (ground : GroundRules R P W.interpretation L)
    (thin : P.Thinning old) (cuts : PerRecipe W L books (fixedData R P books).lang) :
    ∃ S : Z, ZFSet.IsTransitive S ∧ SharedReals (domain S) ∧
      ZFLaws (fixedData R P books).lang (domain S) ∧ ObjectWob (domain S) ∧
      Obstruction (domain S) (familyCode (edgeFilter (bookGraph books))) ∧
      ¬ ObjectBPI (domain S) :=
  shrink_witnesses (E := (fixedData R P books).lang)
    (TACHTSIS_WOB_R5_POSITIVE books ground thin) (obstruction_per_recipe cuts)

theorem TACHTSIS_WOB_R5_UNIFORM (ground : GroundRules R P W.interpretation L)
    (thin : P.Thinning old) (cuts : CofinalCuts W L books (fixedData R P books).lang) :
    SetSeparation (fixedData R P books).lang (familyCode (edgeFilter (bookGraph books))) :=
  TACHTSIS_WOB_R5_REDUCTION ground thin cuts.individual

theorem TACHTSIS_WOB_R5_FRONTS {Q' : Type v'} {N' : Type w'} {P' : DigitOrder Q' N'}
    (ground : GroundRules R P W.interpretation L)
    (fronts : P'.HasFronts old) (transfer : ReadableFrom P P')
    (cuts : PerRecipe W L books (fixedData R P books).lang) :
    SetSeparation (fixedData R P books).lang (familyCode (edgeFilter (bookGraph books))) :=
  TACHTSIS_WOB_R5_REDUCTION ground (transfer.thinning
    (DigitOrder.thinning_of_fronts fronts)) cuts

end RoyalCourtWOB
