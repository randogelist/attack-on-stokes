import RoyalCourtWOB.Spine.BXProduct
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

/-!
## RoyalCourtWOB BX01–BX13

PreLean r1. The scientific target is the joint realization in a Sacks
product extension. These declarations are conditional on the displayed
mathematical data. No concrete forcing model or ZF proof system is fixed.
-/
namespace RoyalCourtWOB

open Codes Codes.Ramified ProductModel
set_option autoImplicit false
noncomputable section

universe u v w a b c

variable {ι : Type u} [LinearOrder ι]
    {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
    {S : ProductSpace old Q N} {H : ProductPoint S}
    {R : RequestCodes old Q N} {L : InitialListings (OldIndex old)} {B : TreeBook ι}

/-- The two assertions have the same request coding, interpretation,
constant book, branch sequence and ramified class. -/
theorem TACHTSIS_WOB_BX_JOINT (d : ProductInputs R L H B) :
    Scheduled R.agenda S.digits old (oldOrder old) d.readings.world.interpretation ∧
    SampleReads (fixedData R S.digits (constantBook B)).universeClass (constantBook B) :=
  d.joint

/-- Direct countable-support instance. The premises exhibit the exact
remaining constructions to be made in a ground and its extension. -/
theorem TACHTSIS_WOB_BX_CS_PRODUCT (A : BookProduct old B)
    (R : RequestCodes old A.Condition A.Name) (L : InitialListings (OldIndex old))
    (H : ProductPoint A.space) (D : GroundReadings H)
    (G : GroundData R A.space.digits D.world.interpretation L)
    (F : ProductFusion A.space.digits old)
    (C : ∀ j, A.ComplementCodes H (fun _ => false) j)
    (T : ∀ j (t : Recipe), D.world.AvailableAt t.inputs j →
      Nonempty (QueryLaw (A.factor (C j)).coordinate (tableData R A.space.digits B).lang t)) :
    Scheduled R.agenda A.space.digits old (oldOrder old) D.world.interpretation ∧
      SampleReads (fixedData R A.space.digits (constantBook B)).universeClass (constantBook B) ∧
      SetSeparation (fixedData R A.space.digits (constantBook B)).lang (blockedCode B) := by
  let d := A.inputs R L H D G F C T
  exact ⟨d.joint.1,d.joint.2,d.separate⟩

theorem TACHTSIS_WOB_BX_CLASS (d : ProductInputs R L H B) :
    let D := fixedData R S.digits (constantBook B)
    ZFLaws D.lang D.universeClass ∧ ObjectWob D.universeClass ∧
      Obstruction D.universeClass (blockedCode B) ∧ ¬ ObjectBPI D.universeClass :=
  ⟨d.joint.class_result.1,d.joint.class_result.2.1,d.joint.obstruct,d.joint.class_result.2.2⟩

theorem TACHTSIS_WOB_BX_REDUCTION (d : ProductInputs R L H B) :
    SetSeparation (fixedData R S.digits (constantBook B)).lang (blockedCode B) :=
  d.separate

theorem TACHTSIS_WOB_BX_COMPARISON (d : ProductInputs R L H B) (M : Z → Prop)
    (cmp : HierarchyComparison (fixedData R S.digits (constantBook B)).lang M) :
    let D := fixedData R S.digits (constantBook B)
    D.universeClass = M ∧ ZFLaws D.lang M ∧ ObjectWob M ∧
      Obstruction M (blockedCode B) ∧ ¬ ObjectBPI M :=
  d.compare cmp

theorem TACHTSIS_WOB_BX_UNIFORM (R : RequestCodes old Q N) (D : GroundReadings H)
    (L : InitialListings (OldIndex old)) (B : TreeBook ι)
    (g : GroundData R S.digits D.world.interpretation L)
    (f : ProductFusion S.digits old)
    (cuts : FactoredCuts D.world L B (tableData R S.digits B).lang) :
    SetSeparation (fixedData R S.digits (constantBook B)).lang (blockedCode B) :=
  TACHTSIS_WOB_R5_UNIFORM (W := D.world) (R := R) (books := constantBook B)
    g.rules (BX03 f) (BX11 (S := S) R D.world L B cuts).1

/-- A concrete obstruction to interpreting the joint data in a full class. -/
theorem TACHTSIS_WOB_BX_MISSING_EXTENSION (d : ProductInputs R L H B) :
    ∃ U, Ultra U ∧ ExtendsFamily (edgeFilter (bookGraph (constantBook B))) U ∧
      ¬ (fixedData R S.digits (constantBook B)).universeClass (familyCode U) :=
  d.missing_family

open ProductModel.ProofTransfer

/-- A semantic consistency statement for a supplied sound language. -/
theorem TACHTSIS_WOB_BX_SEMANTIC (d : ProductInputs R L H B) {M : Z → Prop}
    (cmp : HierarchyComparison (fixedData R S.digits (constantBook B)).lang M)
    {A : Type a} {K : Calculus A} {q : Question A}
    (r : ClassReading K q (fixedData R S.digits (constantBook B)).lang M) :
    Consistent K q.theory :=
  class_consistency r cmp d.joint.class_result

/-- Separate metatheorem about finite translations. Both interpretations
are actual hypotheses, including the translated positive and negative
sentences in FragmentForcing. Instantiating them for ZF is open in Lean. -/
theorem TACHTSIS_WOB_BX_RELATIVE {A : Type a} {J : Type b} {C : Type c}
    {target : Calculus A} {ground : Calculus J} {base : Calculus C}
    {q : Question A} {g : J → Prop} {zf : C → Prop}
    (constructibility : FiniteInterpretation ground g base zf)
    (forcing : FragmentForcing target q ground g) :
    Consistent base zf → Consistent target q.theory :=
  relative_consistency constructibility forcing

end
end RoyalCourtWOB
