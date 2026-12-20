import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.Spine.Products
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.Spine.Tower
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main

/-!
The selected Grand datum separates into its analytic completions and the
represented Grand RH assertion. The arithmetic route uses a single
standard automorphic universe and no assumed selected line law.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open Infrastructure SplitPNT

variable {T : Tower} {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}

theorem O03_iff_completion_and_grand :
    GrandData selectedFamilies.grand ↔
      HasCompletions selectedFamilies.grand ∧ GRAND_RH selectedFamilies.grand :=
  grand_iff _

theorem O03_of_grand_rh (a : SelectedRealization.Completions)
    (cx : GRAND_RH selectedFamilies.grand) : GrandData selectedFamilies.grand :=
  grand_of_completions (G := selectedFamilies.grand) (fun g => ⟨a g⟩) cx

theorem O03_of_standard_products (p : ResidualProducts selectedFamilies.grand U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    GrandData selectedFamilies.grand :=
  p.data cx

theorem O03_of_cover (a : SelectedRealization.Completions)
    (cover : StandardCover selectedFamilies.grand U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    GrandData selectedFamilies.grand :=
  grand_of_cover (G := selectedFamilies.grand) (fun g => ⟨a g⟩) cover cx

theorem URH_of_grand (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (a : SelectedRealization.Completions) (cx : GRAND_RH selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data prime (O03_of_grand_rh a cx) h f m

theorem URH_of_count_and_grand (data : TowerBackground T)
    (count : O02.CX_CHEBOTAREV_IDENTITY)
    (p : ResidualProducts selectedFamilies.grand U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02.O02_of_identity_count T count)
    (O03_of_standard_products p cx) h f m

/-- The same universe supplies O03, both GL(1) sectors and the
standard factors for the normalized motivic products. -/
theorem URH_of_count_and_standard {M : StripLFamily} (data : TowerBackground T)
    (count : O02.CX_CHEBOTAREV_IDENTITY)
    (grand : ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  O04.URH_of_count_and_automorphy data count (O03_of_standard_products grand cx)
    hecke finite motivic products cx

/-- Reusing the usual finite-order class-field route requires no GL(1)
realization of the finite labels. -/
theorem URH_of_count_standard_and_class_field {M : StripLFamily}
    (data : TowerBackground T) (count : O02.CX_CHEBOTAREV_IDENTITY)
    (grand : ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  O04.URH_of_count_and_class_field data count (O03_of_standard_products grand cx)
    hecke finite motivic products cx

/-- No hypothesis in this theorem is a selected line law or a frozen
sector. All arithmetic model assumptions and the cofinal fieldwise
effective implication remain visible. -/
theorem URH_of_common_standard {M : StripLFamily} (data : TowerBackground T)
    (stages : TrivialStages T U)
    (grand : ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02_of_trivial_stages stages cx)
    (O03_of_standard_products grand cx)
    (O04.O04_of_gl1 hecke (O04.gl1_of_grand cx))
    (O04.O05_of_gl1 finite (O04.gl1_of_grand cx))
    (O04.O06_of_automorphy motivic products cx)

/-- The classical inputs for the tower and effective theorem are
explicit here. This instantiation passes through all six original roots. -/
theorem URH_of_standard_and_effective {M : StripLFamily} (T : Tower)
    (D : ∀ j, FieldCompletion (T.stage j).K)
    (relative : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (K →ₐ[ℚ] (T.stage j).K) → PuncturedFactor K (T.stage j).K)
    (trivial : UnboundedLevels (fun j => ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
      WX01.OmitsFactors (D j).continuation.value (U.standardL k 1 π)))
    (effective : O02.EffectiveChebotarev)
    (grand : ResidualProducts selectedFamilies.grand U)
    (hecke : O04.GL1Model selectedFamilies.hecke U)
    (finite : O04.GL1Model selectedFamilies.finiteHecke U)
    (motivic : O04.Identifies selectedFamilies.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_common_standard (tower_of_relative T D relative)
    (stages_of_effective (T := T) (U := U) D trivial effective)
    grand hecke finite motivic products cx

#print axioms match_self
#print axioms right_of_line
#print axioms input_iff_line
#print axioms completions_of_data
#print axioms grand_of_completions
#print axioms grand_iff
#print axioms grand_iff_rh
#print axioms Scope.punctured_rh
#print axioms Scope.punctured_no_completions
#print axioms Scope.punctured_no_data
#print axioms Factor.line
#print axioms ProductAt.completion
#print axioms ProductAt.line
#print axioms ProductAt.input
#print axioms ResidualProducts.completions
#print axioms ResidualProducts.data
#print axioms grand_of_cover
#print axioms tower_of_relative
#print axioms dedekind_of_trivial
#print axioms cofinal_of_grand
#print axioms O02_of_trivial_stages
#print axioms stages_of_effective
#print axioms O03_iff_completion_and_grand
#print axioms O03_of_grand_rh
#print axioms O03_of_standard_products
#print axioms O03_of_cover
#print axioms URH_of_grand
#print axioms URH_of_count_and_grand
#print axioms URH_of_count_and_standard
#print axioms URH_of_count_standard_and_class_field
#print axioms URH_of_common_standard
#print axioms URH_of_standard_and_effective

end Secondgen.Admission.OddURH.O03

end
