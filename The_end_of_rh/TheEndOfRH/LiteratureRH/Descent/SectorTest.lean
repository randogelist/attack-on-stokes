import TheEndOfRH.LiteratureRH.Descent.CarrierObstruction

import TheEndOfRH.LiteratureRH.Descent.RationalGrand

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.SectorTest
open LanglandsAssembly CanonicalProviders CarrierObstruction

/-- Auxiliary family for testing logical dependencies. -/
def testData (F : RHFamilyData) (A H : StripLFamily) (G : LanglandsFamily) :
    RHFamilyData := { F with finiteHecke := A, hecke := H, grand := G }

/-- All sectors outside the three under test remain fixed. -/
theorem law_iff (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (A H : StripLFamily) (G : LanglandsFamily) :
    UNIVERSAL_RH (root (testData F A H G)) ↔
      FINITE_HECKE_GRH A ∧ GENERAL_HECKE_GRH H ∧ GRAND_RH G := by
  constructor
  · exact laws (testData F A H G)
  · rintro ⟨ha, hh, hg⟩
    have hc : ∀ i, UNIVERSAL_RH
        (downwardTagFamily literalDirichletFamily (testData F A H G) i) := by
      intro i
      cases i with
      | original => exact restrictRH (canonicalOriginalCover literalDirichletFamily F) hu
      | grand => exact hg
      | generalHecke => exact hh
      | representedDedekind =>
        exact restrictRH (canonicalRepresentedDedekindCover literalDirichletFamily F) hu
      | literalDedekind =>
        exact restrictRH (canonicalLiteralDedekindCover literalDirichletFamily F) hu
      | finiteHecke => exact ha
      | dirichlet => exact restrictRH (dirichlet F) hu
      | motivic => exact restrictRH (canonicalMotivicCover literalDirichletFamily F) hu
    rintro ⟨i, L⟩ s hz
    exact hc i L s hz

def toggle (b : Bool) (H : StripLFamily) : StripLFamily :=
  if b then H else noStrip

def toggleGrand (b : Bool) (G : LanglandsFamily) : LanglandsFamily :=
  if b then G else noGrand

theorem stripStatus (H : StripLFamily) (h : CX_RH06 H) (b : Bool) :
    FINITE_HECKE_GRH (toggle b H) ∧ (CX_RH06 (toggle b H) ↔ b = true) := by
  cases b with
  | false =>
    refine ⟨fun L => Empty.elim L, ?_⟩
    constructor
    · intro he
      obtain ⟨L⟩ := he.1
      exact Empty.elim L
    · intro he
      cases he
  | true => exact ⟨h.2, fun _ => rfl, fun _ => h⟩

theorem grandStatus (G : LanglandsFamily) (h : CX_RH18 G) (b : Bool) :
    GRAND_RH (toggleGrand b G) ∧ (CX_RH18 (toggleGrand b G) ↔ b = true) := by
  cases b with
  | false =>
    refine ⟨fun L => Empty.elim L, ?_⟩
    constructor
    · intro he
      obtain ⟨L⟩ := he.1
      exact Empty.elim L
    · intro he
      cases he
  | true => exact ⟨h.2, fun _ => rfl, fun _ => h⟩

theorem pattern (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (A H : StripLFamily) (G : LanglandsFamily)
    (ha : CX_RH06 A) (hh : CX_RH10 H) (hg : CX_RH18 G) (a b c : Bool) :
    ∃ V : RHFamilyData, V.dedekind = F.dedekind ∧ V.artin = F.artin ∧
      V.motivic = F.motivic ∧ UNIVERSAL_RH (root V) ∧
      (CX_RH06 V.finiteHecke ↔ a = true) ∧
      (CX_RH10 V.hecke ↔ b = true) ∧ (CX_RH18 V.grand ↔ c = true) := by
  obtain ⟨ua, ea⟩ := stripStatus A ha a
  obtain ⟨ub, eb⟩ := stripStatus H hh b
  obtain ⟨uc, ec⟩ := grandStatus G hg c
  exact ⟨testData F (toggle a A) (toggle b H) (toggleGrand c G), rfl, rfl, rfl,
    (law_iff F hu _ _ _).mpr ⟨ua, ub, uc⟩, ea, eb, ec⟩

/-- Independently switch each test sector on or off. All positive cases use
Dirichlet data. Both statistics are quantified because the zero law ignores them. -/
theorem allEight (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (p : RationalGrand.Block → ℕ → TestFunction → ℝ)
    (z : RationalGrand.Block → TestFunction → ℝ) (a b c : Bool) :
    ∃ V : RHFamilyData, V.dedekind = F.dedekind ∧ V.artin = F.artin ∧
      V.motivic = F.motivic ∧ UNIVERSAL_RH (root V) ∧
      (CX_RH06 V.finiteHecke ↔ a = true) ∧
      (CX_RH10 V.hecke ↔ b = true) ∧ (CX_RH18 V.grand ↔ c = true) := by
  obtain ⟨ha, hh, hg⟩ := RationalGrand.triple F hu p z
  exact pattern F hu _ _ _ ha hh hg a b c

#print axioms allEight
#print axioms law_iff
#print axioms pattern
end TheEndOfRH.LiteratureRH.Descent.SectorTest
