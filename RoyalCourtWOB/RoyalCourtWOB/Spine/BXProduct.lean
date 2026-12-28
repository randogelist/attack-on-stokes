import RoyalCourtWOB.Spine.BXProductOrder
import RoyalCourtWOB.Spine.BX10
import RoyalCourtWOB.Spine.BX11
import RoyalCourtWOB.Spine.BX13

/-!
Shared data for the shorter product proof. These inputs are required
at a fixed product point. Constructing them in a forcing model is a
separate problem. The r7 cut interface is optional.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified
set_option autoImplicit false
noncomputable section

universe u v w

variable {ι : Type u} [LinearOrder ι]
    {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
    {S : ProductSpace old Q N} {H : ProductPoint S}
    {R : RequestCodes old Q N} {L : InitialListings (OldIndex old)} {B : TreeBook ι}

/-- The product data do not include Scheduled, SampleReads, an
ultrafilter, a class identification or a proof of consistency. -/
structure ProductInputs (R : RequestCodes old Q N) (L : InitialListings (OldIndex old))
    (H : ProductPoint S) (B : TreeBook ι) where
  readings : GroundReadings H
  ground : GroundData R S.digits readings.world.interpretation L
  fusion : ProductFusion S.digits old
  factor : ∀ j : OldIndex old, Factor H B (fun _ => false) j
  truth : ∀ j (t : Recipe), readings.world.AvailableAt t.inputs j →
    Nonempty (QueryLaw (factor j).coordinate (tableData R S.digits B).lang t)

def BookProduct.inputs (A : BookProduct old B)
    (R : RequestCodes old A.Condition A.Name) (L : InitialListings (OldIndex old))
    (H : ProductPoint A.space) (D : GroundReadings H)
    (G : GroundData R A.space.digits D.world.interpretation L)
    (F : ProductFusion A.space.digits old)
    (C : ∀ j, A.ComplementCodes H (fun _ => false) j)
    (T : ∀ j (t : Recipe), D.world.AvailableAt t.inputs j →
      Nonempty (QueryLaw (A.factor (C j)).coordinate (tableData R A.space.digits B).lang t)) :
    ProductInputs R L H B where
  readings := D
  ground := G
  fusion := F
  factor := fun j => A.factor (C j)
  truth := T

namespace ProductInputs

variable (d : ProductInputs R L H B)

theorem localForcing : LocalForcing d.readings.world B (tableData R S.digits B).lang :=
  fun j t ht => ⟨(d.factor j).coordinate,d.truth j t ht⟩

theorem joint : Joint R S.digits d.readings.world.interpretation B :=
  BX10 R d.readings.world B d.ground d.fusion d.localForcing

include d in
theorem separate : SetSeparation (fixedData R S.digits (constantBook B)).lang (blockedCode B) :=
  d.joint.separation

include d in
theorem compare {M : Z → Prop}
    (c : HierarchyComparison (fixedData R S.digits (constantBook B)).lang M) :
    let E := (fixedData R S.digits (constantBook B)).lang
    model E = M ∧ ZFLaws E M ∧ ObjectWob M ∧ Obstruction M (blockedCode B) ∧ ¬ ObjectBPI M := by
  obtain ⟨hz,hw,hn⟩ := BX12_transfer c d.joint.class_result
  exact ⟨BX12_identify c,hz,hw,BX12_obstruction c d.joint.obstruct,hn⟩

include d in
theorem missing_family :
    ∃ U, Ultra U ∧ ExtendsFamily (edgeFilter (bookGraph (constantBook B))) U ∧
      ¬ (fixedData R S.digits (constantBook B)).universeClass (familyCode U) := by
  obtain ⟨U,hu,he⟩ := BX13_ambient_extension (edgeFilter_proper (book_cuts (constantBook B)))
  refine ⟨U,hu,he,?_⟩
  intro hm
  obtain ⟨a,z,hs,ho⟩ := d.joint.2 U hm hu
  obtain ⟨e,hg,hmn⟩ := sampled_conflict (constantBook B) a z (readColor U) hs ho
  exact color_of_extension hu he e hg hmn

end ProductInputs

/-- The extra coding in BX11 also recovers the original r7 endpoint.
It is intentionally absent from ProductInputs. -/
theorem BX11 (R : RequestCodes old Q N) (W : TapeWorld old S.digits)
    (L : InitialListings (OldIndex old)) (B : TreeBook ι)
    (h : FactoredCuts W L B (tableData R S.digits B).lang) :
    CofinalCuts W L (constantBook B) (fixedData R S.digits (constantBook B)).lang ∧
      PerRecipe W L (constantBook B) (fixedData R S.digits (constantBook B)).lang := by
  rw [BX07] at h
  exact ⟨cofinalCuts_of_factored h,perRecipe_of_factored h⟩

end
end RoyalCourtWOB.ProductModel
