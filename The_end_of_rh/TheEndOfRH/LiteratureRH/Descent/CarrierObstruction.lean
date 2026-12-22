import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.CarrierObstruction
open LanglandsAssembly CanonicalProviders TheEndOfRH.RHAxioms

theorem laws (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    FINITE_HECKE_GRH F.finiteHecke ∧ GENERAL_HECKE_GRH F.hecke ∧ GRAND_RH F.grand :=
  ⟨restrictRH (canonicalFiniteHeckeCover literalDirichletFamily F) hu,
    restrictRH (canonicalGeneralHeckeCover literalDirichletFamily F) hu,
    restrictRH (grand F) hu⟩

theorem selectedLaws (hu : UNIVERSAL_RH selectedUniversal) :
    FINITE_HECKE_GRH selectedFamilies.finiteHecke ∧
    GENERAL_HECKE_GRH selectedFamilies.hecke ∧ GRAND_RH selectedFamilies.grand :=
  laws selectedFamilies hu

/-- Test data only. The selected family is unchanged. -/
def noStrip : StripLFamily where
  Object := Empty
  value := fun x => Empty.elim x
  holomorphic := fun x => Empty.elim x
  nonzero := fun x => Empty.elim x

def noGrand : LanglandsFamily where
  Datum := Empty
  nontrivialZero := fun x => Empty.elim x
  primeStatistic := fun x => Empty.elim x
  zeroStatistic := fun x => Empty.elim x

def vacant (F : RHFamilyData) : RHFamilyData :=
  { F with grand := noGrand, hecke := noStrip, finiteHecke := noStrip }

theorem cover (F : RHFamilyData) : ZeroCover (root (vacant F)) (root F) := by
  refine taggedFamily_cover_of_components
    (downwardTagFamily literalDirichletFamily (vacant F)) (root F) ?_
  intro t
  cases t with
  | original => exact canonicalOriginalCover literalDirichletFamily F
  | grand => exact fun x => Empty.elim x
  | generalHecke => exact fun x => Empty.elim x
  | representedDedekind => exact canonicalRepresentedDedekindCover literalDirichletFamily F
  | literalDedekind => exact canonicalLiteralDedekindCover literalDirichletFamily F
  | finiteHecke => exact fun x => Empty.elim x
  | dirichlet => exact canonicalDirichletCover literalDirichletFamily F
  | motivic => exact canonicalMotivicCover literalDirichletFamily F

theorem counterexample (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    ∃ G : RHFamilyData, G.dedekind = F.dedekind ∧ G.artin = F.artin ∧
      G.motivic = F.motivic ∧ UNIVERSAL_RH (root G) ∧ Nonempty (root G).Object ∧
      ¬ CX_RH06 G.finiteHecke ∧ ¬ CX_RH10 G.hecke ∧ ¬ CX_RH18 G.grand := by
  have hn : ¬ Nonempty Empty := fun ⟨x⟩ => Empty.elim x
  exact ⟨vacant F, rfl, rfl, rfl, restrictRH (cover F) hu, root_nonempty _,
    fun h => hn h.1, fun h => hn h.1, fun h => hn h.1⟩

theorem noUniformProvider (hu : UNIVERSAL_RH selectedUniversal) :
    ¬ (∀ G : RHFamilyData, G.dedekind = literalDedekindFamily →
      UNIVERSAL_RH (root G) → CX_RH06 G.finiteHecke ∨ CX_RH10 G.hecke ∨ CX_RH18 G.grand) := by
  obtain ⟨G, hd, _, _, hg, _, n6, n10, n18⟩ := counterexample selectedFamilies hu
  intro h
  exact (h G hd hg).elim n6 (fun h' => h'.elim n10 n18)

#print axioms laws
#print axioms selectedLaws
#print axioms cover
#print axioms counterexample
#print axioms noUniformProvider
end TheEndOfRH.LiteratureRH.Descent.CarrierObstruction
