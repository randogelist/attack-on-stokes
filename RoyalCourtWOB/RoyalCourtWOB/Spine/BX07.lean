import RoyalCourtWOB.Spine.BX06
import RoyalCourtWOB.Spine.TapeWorld

/-!
BX07. Reconstruct the entire language, including records over new fiber
parameters, from the ground row relation, comparison and numerical traces.
The formula used for the query is uniform in the recipe argument.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified Matching
set_option autoImplicit false
noncomputable section

universe u v w

variable {ι : Type u} [LinearOrder ι]
    {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}

def constantBook (B : TreeBook ι) : Vertex → TreeBook ι := fun _ => B

def packedRecord (t : LegTable) (a : Vertex) : Set ℕ :=
  vertexCode (packSeeds (fun m => pairVertex (pairVertex a (t false m))
    (pairVertex a (t true m))))

/-- The parameter a ranges over the current real domain. -/
def fromTables (rows : Family) (r : BaseRel) (T : ι → LegTable) : Data where
  rows := rows
  compareOld := r
  records := fun s => ∃ a i, packedRecord (T i) a = s

def tableData (R : RequestCodes old Q N) (P : DigitOrder Q N) (B : TreeBook ι) : Data :=
  fromTables (GroundRows.rowGraph (R.agenda.levels P old (oldOrder old)))
    (oldOrder old) (recordsAt B)

theorem record_eq (B : TreeBook ι) (a : Vertex) (i : ι) :
    packedRecord (recordsAt B i) a =
      vertexCode (packSeeds (layerSeeds (constantBook B) a i)) := by
  apply congrArg vertexCode
  apply congrArg packSeeds
  funext m
  change pairVertex (pairVertex a (recordsAt B i false m))
      (pairVertex a (recordsAt B i true m)) =
    pairVertex (pairVertex a (B.imageAt i false (TreeBook.seedAt m)))
      (pairVertex a (B.imageAt i true (TreeBook.seedAt m)))
  rw [BX06 B i false m,BX06 B i true m]

theorem catalog_eq (B : TreeBook ι) :
    (fun s => ∃ a i, packedRecord (recordsAt B i) a = s) = seedCatalog (constantBook B) := by
  funext s
  apply propext
  constructor
  · rintro ⟨a,i,h⟩
    exact ⟨a,i,(record_eq B a i).symm.trans h⟩
  · rintro ⟨a,i,h⟩
    exact ⟨a,i,(record_eq B a i).trans h⟩

theorem BX07 (R : RequestCodes old Q N) (P : DigitOrder Q N) (B : TreeBook ι) :
    tableData R P B = fixedData R P (constantBook B) := by
  unfold tableData fromTables
  rw [catalog_eq B]
  rfl

/-- Equality of tables suffices for agreement of satisfaction and the
whole hierarchy, without any comparison of the two generic filters. -/
theorem tables_invariant {r r' : BaseRel} {rows rows' : Family} {T U : ι → LegTable}
    (hr : rows = rows') (hc : r = r') (ht : ∀ i b m, T i b m = U i b m) :
    let D := fromTables rows r T
    let D' := fromTables rows' r' U
    D.universeClass = D'.universeClass ∧
      ∀ t : Recipe, t.query D.lang = t.query D'.lang := by
  have he : T = U := funext (fun i => funext (fun b => funext (ht i b)))
  subst U
  subst rows'
  subst r'
  exact ⟨rfl,fun _ => rfl⟩

/-- Only the leaf reals are bounded. The family code itself is never
assumed to be available below the cut. -/
theorem BX07_capture (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (B : TreeBook ι) (W : TapeWorld old P) (i : OldIndex old)
    {U : Family} (hu : (fixedData R P (constantBook B)).universeClass (familyCode U)) :
    ∃ (t : Recipe) (j : OldIndex old), i ≤ j ∧ W.AvailableAt t.inputs j ∧
      t.query (tableData R P B).lang = readColor U := by
  rw [BX07]
  obtain ⟨t,ht⟩ := query_recipe (E := (fixedData R P (constantBook B)).lang) hu
  obtain ⟨j,hj,h⟩ := W.finite_cut t.inputs i
  exact ⟨t,j,hj,h,ht⟩

end
end RoyalCourtWOB.ProductModel
