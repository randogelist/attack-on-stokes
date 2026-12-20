import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Fields
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Strip
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Literal

/-!
# Reuse existing arithmetic infrastructure before asking for residual inputs

The generic target takes F as a parameter. Only the selected specialization
uses the project's fixed family. The Artin comparison is required at the
thirteen-result endpoint, independently of the tagged Universal statement.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open GrandReadout

/-- On products of translated characters the existing presentation supplies
both a completion and a test. No second identification is requested. -/
def GrandData (G : LanglandsFamily) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ∃ a : GrandReadout.Completed (G.nontrivialZero g), Input a

theorem GrandData.line {G : LanglandsFamily} (data : GrandData G) : GRAND_RH G := by
  intro g
  by_cases h : Nonempty (CharacterPresentation (G.nontrivialZero g))
  · obtain ⟨P⟩ := h
    exact (character_test P).line
  obtain ⟨a, ha⟩ := data g h
  exact ha.line

/-- Three independent existing interfaces for a represented strip sector. -/
def Sector (H : StripLFamily) (G : LanglandsFamily) : Prop :=
  Nonempty (WX03.BlockModel H) ∨ Residual H G ∨ WX03.OtherZeros H

theorem Sector.line {H : StripLFamily} {G : LanglandsFamily} (data : Sector H G)
    (hg : GRAND_RH G) (hd : ALL_FIELD_DEDEKIND_RH) : UNIVERSAL_RH H.marked := by
  rcases data with model | he | hz
  · obtain ⟨M⟩ := model
    exact blocks_line M
  · exact strip_line hg he
  · exact restrictRH ((WX03.cover_iff_other_zeros H).mpr hz)
      (ALL_FIELD_DEDEKIND_TO_LITERAL_FAMILY hd)

/-- The same upper-sector tests can be used with any realization of the
literal all-field assertion, including the fieldwise W18 lift route. -/
theorem of_fields (F : RHFamilyData) (hd : ALL_FIELD_DEDEKIND_RH)
    (g : GrandData F.grand) (h : Sector F.hecke F.grand)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) :=
  universal F g.line (h.line g.line hd) hd (f.line g.line hd) (m.line g.line hd)

theorem attached (F : RHFamilyData) (fields : ResidualFieldData)
    (g : GrandData F.grand) (h : Sector F.hecke F.grand)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) :=
  of_fields F (residual_fields fields) g h f m

theorem attached_native (F : RHFamilyData) (fields : ResidualFieldData)
    (g : GrandData F.grand) (h : Sector F.hecke F.grand)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand)
    (B : NativeArtinMeromorphicFamily) (P : BrauerSamples F.finiteHecke B)
    (R : NativeArtinOrderReadout F.artin B) :
    RHOnlyResults (canonicalFamily F) (canonicalData F) ∧ NATIVE_ARTIN_RH B := by
  have hd := residual_fields fields
  have hf := f.line g.line hd
  exact ⟨assemble F g.line (h.line g.line hd) hd hf (m.line g.line hd) (P.orders R),
    P.native hf⟩

/-- The selected Universal statement has no Artin premise. -/
theorem selected (fields : ResidualFieldData)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  attached selectedFamilies fields g h f m

theorem selected_native (fields : ResidualFieldData)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand)
    (B : NativeArtinMeromorphicFamily) (P : BrauerSamples selectedFamilies.finiteHecke B)
    (R : NativeArtinOrderReadout selectedFamilies.artin B) :
    RHOnlyResults selectedUniversal selectedFamilies ∧ NATIVE_ARTIN_RH B :=
  attached_native selectedFamilies fields g h f m B P R

/-- A line proof in the general Hecke sector and independent field rows
can take the place of the global family of gamma completions. -/
theorem attached_rows (F : RHFamilyData) (g : GrandData F.grand)
    (h : Residual F.hecke F.grand) (rows : ResidualRows F.hecke)
    (f : Sector F.finiteHecke F.grand) (m : Sector F.motivic F.grand) :
    UNIVERSAL_RH (canonicalFamily F) := by
  have hh := strip_line g.line h
  have hd := fields_of_rows hh rows
  exact universal F g.line hh hd (f.line g.line hd) (m.line g.line hd)

/-- Keep the prior joint lifts where available. Only the uncovered fields
need a lift here. The selected Hecke cover is obtained from the same lifts. -/
theorem selected_lifts (A : SelectedRealization.Completions)
    (r : SelectedRealization.Lifts A)
    (fields : ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K →
      ∃ L, WX02.ClassTest.Same (r L).row.coeff (WX01.idealCounts K))
    (g : GrandData selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal := by
  have hh := GRAND_TO_GENERAL_HECKE selectedFamilies.grand selectedFamilies.hecke
    (SelectedRealization.hecke r) g.line
  have rows : ResidualRows selectedFamilies.hecke := by
    intro K k nk he
    obtain ⟨L, hl⟩ := fields K he
    exact ⟨(r L).row, hl⟩
  have hd := fields_of_rows (H := selectedFamilies.hecke) hh rows
  exact universal selectedFamilies g.line hh hd (f.line g.line hd) (m.line g.line hd)

#print axioms attached_rows
#print axioms principal_ordered
#print axioms principal_arithmetic
#print axioms balance_iff
#print axioms field_of_embedding
#print axioms field_prime
#print axioms all_fields_weighted
#print axioms pairs_five
#print axioms GrandData.line
#print axioms Sector.line
#print axioms attached
#print axioms attached_native
#print axioms selected
#print axioms selected_native
#print axioms selected_lifts

end Secondgen.Admission.OddURH.Infrastructure

end
