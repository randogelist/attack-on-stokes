import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Products
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.main

/-!
The reductions keep the family fixed. The forward implications use
the original tagged inclusions, and the converse reuses the URH receiver.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH Infrastructure SplitPNT

variable {F : RHFamilyData} {T : Tower} {M : StripLFamily}
    {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}

/-- Under the other field and Grand inputs, exactly the complementary
objects remain at a frozen sector. -/
theorem sector_iff_remainder (H : StripLFamily) {G : LanglandsFamily}
    (hg : GRAND_RH G) (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily) :
    Sector H G ↔ (remainder H).RH :=
  (O04.sector_iff_line (H := H) hg hd).trans (line_iff_remainder H)

theorem canonical_iff_remainders (F : RHFamilyData)
    (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily)
    (g : GrandData F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) ↔
      (remainder F.hecke).RH ∧ (remainder F.finiteHecke).RH := by
  constructor
  · intro h
    exact ⟨(line_iff_remainder F.hecke).mp
      (restrictRH (canonicalGeneralHeckeCover literalDirichletFamily (canonicalData F)) h),
      (line_iff_remainder F.finiteHecke).mp
      (restrictRH (canonicalFiniteHeckeCover literalDirichletFamily (canonicalData F)) h)⟩
  · rintro ⟨hh, hf⟩
    exact universal_of_literal F hd g
      ((sector_iff_remainder F.hecke g.line hd).mpr hh)
      ((sector_iff_remainder F.finiteHecke g.line hd).mpr hf) m

/-- R03 at the exact six-root interface, parametrized before selection. -/
theorem canonical_of_six (F : RHFamilyData)
    (data : TowerBackground T) (prime : CX_PNT_SPLIT_FOURTH T)
    (g : GrandData F.grand)
    (h : O04.GL1Model (remainder F.hecke) U)
    (f : O04.GL1Model (remainder F.finiteHecke) U)
    (m : Sector F.motivic F.grand) (cx : O04.GL1_GRH U) :
    UNIVERSAL_RH (canonicalFamily F) :=
  universal_of_literal F (literal_of_fourth data prime) g
    (sector_of_remainder F.grand h cx) (sector_of_remainder F.grand f cx) m

/-- Same T, U, M and same field assumptions as O01.URH_of_cofinal_matches.
The degree-one models are requested only on the two subfamilies. -/
theorem canonical_of_cofinal (F : RHFamilyData)
    (factors : O01.TailFactors T) (models : O01.CofinalMatches T U)
    (grand : O03.ResidualProducts F.grand U)
    (h : O04.GL1Model (remainder F.hecke) U)
    (f : O04.GL1Model (remainder F.finiteHecke) U)
    (motivic : O04.Identifies F.motivic M)
    (products : O04.StandardProducts M U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    UNIVERSAL_RH (canonicalFamily F) :=
  universal_of_literal F (O01.literal_of_cofinal_matches factors models (O04.gl1_of_grand cx))
    (O03.ResidualProducts.data (G := F.grand) grand cx)
    (sector_of_remainder F.grand h (O04.gl1_of_grand cx))
    (sector_of_remainder F.grand f (O04.gl1_of_grand cx))
    (O04.sector_of_automorphy motivic products cx)

end Secondgen.Admission.OddURH.R03

end
