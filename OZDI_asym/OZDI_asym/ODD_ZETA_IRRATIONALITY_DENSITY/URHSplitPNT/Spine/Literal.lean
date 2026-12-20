import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Fourth

/-!
# Use the literal family without a global continuation constructor

The branch selection and tags are the existing ones from
URHInfrastructure.main and URHInfrastructure.Spine.Strip. Both
Dedekind tags take the same literal line theorem.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Infrastructure LanglandsAssembly TheEndOfRH

theorem literal_of_fourth {T : Tower} (data : TowerBackground T)
    (cx : CX_PNT_SPLIT_FOURTH T) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily :=
  literal_of_means data (fourth_levels cx)

theorem sector_of_literal {H : StripLFamily} {G : LanglandsFamily}
    (data : Sector H G) (hg : GRAND_RH G)
    (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily) :
    UNIVERSAL_RH H.marked := by
  rcases data with model | he | hz
  · obtain ⟨M⟩ := model
    exact blocks_line M
  · exact strip_line hg he
  · exact restrictRH ((WX03.cover_iff_other_zeros H).mpr hz) hd

theorem universal_of_literal (F : RHFamilyData)
    (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily)
    (g : GrandData F.grand) (h : Sector F.hecke F.grand)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) := by
  have hg := g.line
  have hh := sector_of_literal h hg hd
  have hf := sector_of_literal f hg hd
  have hm := sector_of_literal m hg hd
  rintro ⟨tag, L⟩
  cases tag with
  | original => exact literal_dirichlet_line L
  | grand => exact hg L
  | generalHecke => exact hh L
  | representedDedekind => exact hd L
  | literalDedekind => exact hd L
  | finiteHecke => exact hf L
  | dirichlet => exact literal_dirichlet_line L
  | motivic => exact hm L

end Secondgen.Admission.OddURH.SplitPNT

end
