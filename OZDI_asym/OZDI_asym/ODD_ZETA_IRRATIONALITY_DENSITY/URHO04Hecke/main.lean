import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.Spine.Automorphic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main
import GeneralHeckeGRH.Statement
import FiniteHeckeGRH.Statement
import MotivicRH.Statement

/-!
O04 and the two other uses of the same Sector predicate.
The project RH abbreviations are statements on represented families.
The arithmetic entries keep the GL(1) matches and the normalized
motivic product separate from the conjecture on standard L-functions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O04

open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly
open Infrastructure SplitPNT

theorem O04_of_hecke_grh (cx : GENERAL_HECKE_GRH selectedFamilies.hecke) :
    Sector selectedFamilies.hecke selectedFamilies.grand :=
  sector_of_line cx

theorem O05_of_finite_hecke_grh (cx : FINITE_HECKE_GRH selectedFamilies.finiteHecke) :
    Sector selectedFamilies.finiteHecke selectedFamilies.grand :=
  sector_of_line cx

theorem O06_of_motivic_rh (cx : MOTIVIC_RH selectedFamilies.motivic) :
    Sector selectedFamilies.motivic selectedFamilies.grand :=
  sector_of_line cx

/-- A direct route from the existing arithmetic Hecke row lifts. -/
theorem O04_of_lifts {A : SelectedRealization.Completions}
    (lifts : SelectedRealization.Lifts A) (g : GrandData selectedFamilies.grand) :
    Sector selectedFamilies.hecke selectedFamilies.grand :=
  O04_of_hecke_grh (GRAND_TO_GENERAL_HECKE _ _ (SelectedRealization.hecke lifts) g.line)

theorem O05_of_class_field
    (p : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    Sector selectedFamilies.finiteHecke selectedFamilies.grand :=
  sector_of_class_field p

variable {U : GrandRHArithmeticSkeleton.AutomorphicUniverse} {M : StripLFamily}

theorem O04_of_gl1 (model : GL1Model selectedFamilies.hecke U) (cx : GL1_GRH U) :
    Sector selectedFamilies.hecke selectedFamilies.grand :=
  sector_of_gl1 model cx

theorem O05_of_gl1 (model : GL1Model selectedFamilies.finiteHecke U) (cx : GL1_GRH U) :
    Sector selectedFamilies.finiteHecke selectedFamilies.grand :=
  sector_of_gl1 model cx

theorem O06_of_automorphy (model : Identifies selectedFamilies.motivic M)
    (products : StandardProducts M U) (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    Sector selectedFamilies.motivic selectedFamilies.grand :=
  sector_of_automorphy model products cx

variable {T : Tower}

/-- Only O04 is replaced in this first application. -/
theorem URH_of_hecke_grh (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand) (cx : GENERAL_HECKE_GRH selectedFamilies.hecke)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data prime g (O04_of_hecke_grh cx) f m

theorem O04_iff_hecke_grh (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand) :
    Sector selectedFamilies.hecke selectedFamilies.grand ↔
      GENERAL_HECKE_GRH selectedFamilies.hecke :=
  sector_iff_line_on_tower data prime g

theorem O05_iff_finite_hecke_grh (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand) :
    Sector selectedFamilies.finiteHecke selectedFamilies.grand ↔
      FINITE_HECKE_GRH selectedFamilies.finiteHecke :=
  sector_iff_line_on_tower data prime g

theorem O06_iff_motivic_rh (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand) :
    Sector selectedFamilies.motivic selectedFamilies.grand ↔
      MOTIVIC_RH selectedFamilies.motivic :=
  sector_iff_line_on_tower data prime g

/-- These three statements concern the represented labels. The equivalence
also explains why assuming them alone cannot establish a realization. -/
theorem URH_iff_represented (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal ↔
      GENERAL_HECKE_GRH selectedFamilies.hecke ∧
      FINITE_HECKE_GRH selectedFamilies.finiteHecke ∧
      MOTIVIC_RH selectedFamilies.motivic := by
  constructor
  · intro h
    exact ⟨restrictRH (canonicalGeneralHeckeCover literalDirichletFamily selectedFamilies) h,
      restrictRH (canonicalFiniteHeckeCover literalDirichletFamily selectedFamilies) h,
      restrictRH selectedMotivicCover h⟩
  · rintro ⟨h, f, m⟩
    exact URH_of_hecke_grh data prime g h
      (O05_of_finite_hecke_grh f) (O06_of_motivic_rh m)

/-- The joint result uses the four exposed arithmetic identifications and
one common automorphic universe, with no selected sector line laws as inputs.
The O02 estimate and the O01 and O03 hypotheses remain explicit. -/
theorem URH_of_count_and_automorphy (data : TowerBackground T)
    (count : O02.CX_CHEBOTAREV_IDENTITY)
    (g : GrandData selectedFamilies.grand)
    (hecke : GL1Model selectedFamilies.hecke U)
    (finite : GL1Model selectedFamilies.finiteHecke U)
    (motivic : Identifies selectedFamilies.motivic M)
    (products : StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02.O02_of_identity_count T count) g
    (O04_of_gl1 hecke (gl1_of_grand cx)) (O05_of_gl1 finite (gl1_of_grand cx))
    (O06_of_automorphy motivic products cx)

/-- A second arithmetic entrance avoids a GL(1) identification of the
finite-order family whenever its class-field product is available. -/
theorem URH_of_count_and_class_field (data : TowerBackground T)
    (count : O02.CX_CHEBOTAREV_IDENTITY)
    (g : GrandData selectedFamilies.grand)
    (hecke : GL1Model selectedFamilies.hecke U)
    (p : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (motivic : Identifies selectedFamilies.motivic M)
    (products : StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH selectedUniversal :=
  URH_of_tower_potential data (O02.O02_of_identity_count T count) g
    (O04_of_gl1 hecke (gl1_of_grand cx)) (O05_of_class_field p)
    (O06_of_automorphy motivic products cx)

#print axioms xi_zero
#print axioms zeta_zero_in_strip
#print axioms primitive_zero
#print axioms primitive_line_point
#print axioms outside_iff_off_line
#print axioms line_iff_no_outside
#print axioms residual_of_line
#print axioms sector_of_line
#print axioms residual_iff_line
#print axioms sector_iff_line
#print axioms sector_iff_line_on_tower
#print axioms gl1_of_grand
#print axioms line_of_gl1
#print axioms sector_of_gl1
#print axioms sector_of_class_field
#print axioms line_of_identification
#print axioms line_of_products
#print axioms sector_of_automorphy
#print axioms hecke_pair
#print axioms O04_of_hecke_grh
#print axioms O05_of_finite_hecke_grh
#print axioms O06_of_motivic_rh
#print axioms O04_of_lifts
#print axioms O05_of_class_field
#print axioms O04_of_gl1
#print axioms O05_of_gl1
#print axioms O06_of_automorphy
#print axioms URH_of_hecke_grh
#print axioms O04_iff_hecke_grh
#print axioms O05_iff_finite_hecke_grh
#print axioms O06_iff_motivic_rh
#print axioms URH_iff_represented
#print axioms URH_of_count_and_automorphy
#print axioms URH_of_count_and_class_field

end Secondgen.Admission.OddURH.O04

end
