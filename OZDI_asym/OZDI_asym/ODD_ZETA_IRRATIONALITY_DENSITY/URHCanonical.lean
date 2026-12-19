import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMovingAnchor
import UniversalRH.AxiomaticContext
import GeneralHeckeGRH.FromGrand
import DedekindRH.FromGrandAndHecke
import FiniteHeckeGRH.FromRepresentedDedekind

/-!
# Reduction for the actual tagged Universal RH predicate

The three downward providers are arguments. The Dirichlet leaves are
discharged by the pinned character theorem. The literal Dedekind override
is made before taking any zero-line hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

abbrev canonicalData (F : RHFamilyData) : RHFamilyData :=
  { F with dedekind := literalDedekindFamily }

abbrev canonicalFamily (F : RHFamilyData) : UniversalCompletedLFamily :=
  canonicalDownwardFamily literalDirichletFamily (canonicalData F)

structure DownwardProviders (F : RHFamilyData) where
  hecke : ZeroCover F.hecke.marked (grandMarked F.grand)
  dedekind : ZeroCover (dedekindMarked literalDedekindFamily) F.hecke.marked
  classField : FiniteHeckeDedekindProduct literalDedekindFamily F.finiteHecke

theorem literal_dirichlet_line : UNIVERSAL_RH literalDirichletFamily := by
  intro D s hs
  change InCriticalStrip s ∧ D.value s = 0 at hs
  let _ : NeZero D.modulus := D.nonzero
  exact literal_primitive D.modulus D.character D.primitive s hs.1.1 hs.1.2 hs.2

theorem canonical_iff_grand_motivic (F : RHFamilyData) (C : DownwardProviders F) :
    UNIVERSAL_RH (canonicalFamily F) ↔
      GRAND_RH F.grand ∧ UNIVERSAL_RH F.motivic.marked := by
  constructor
  · intro h
    exact ⟨restrictRH (canonicalGrandCover literalDirichletFamily (canonicalData F)) h,
      restrictRH (canonicalMotivicCover literalDirichletFamily (canonicalData F)) h⟩
  · rintro ⟨hg,hm⟩
    have hh := GRAND_TO_GENERAL_HECKE F.grand F.hecke C.hecke hg
    have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND
      F.hecke literalDedekindFamily C.dedekind hh
    have hf := DEDEKIND_TO_FINITE_HECKE literalDedekindFamily F.finiteHecke C.classField hd
    rintro ⟨tag,L⟩
    cases tag with
    | original => exact literal_dirichlet_line L
    | grand => exact hg L
    | generalHecke => exact hh L
    | representedDedekind => exact hd L
    | literalDedekind => exact hd L
    | finiteHecke => exact hf L
    | dirichlet => exact literal_dirichlet_line L
    | motivic => exact hm L

theorem selected_iff_grand_motivic (C : DownwardProviders selectedFamilies) :
    UNIVERSAL_RH selectedUniversal ↔
      GRAND_RH selectedFamilies.grand ∧ UNIVERSAL_RH selectedFamilies.motivic.marked :=
  canonical_iff_grand_motivic selectedFamilies C

/-- Apply the fieldwise odd-value result at the repository endpoint. -/
theorem field_line_to_dedekind {K : Type} [Field K] [NumberField K]
    (h : FieldLine K) : DedekindFieldRH K := by
  obtain ⟨⟨F,hF⟩,hl⟩ := h
  refine ⟨⟨⟨F,hF.1,hF.2⟩⟩, ?_⟩
  intro G s hs hz
  exact hl G.value ⟨G.holomorphic,G.euler_agreement⟩ s hs.1 hs.2 hz

theorem literal_degree_one {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) : DedekindFieldRH K :=
  field_line_to_dedekind (field_line_degree_one hd)

#print axioms literal_dirichlet_line
#print axioms canonical_iff_grand_motivic
#print axioms selected_iff_grand_motivic
#print axioms literal_degree_one

end Secondgen.Admission.OddURH

end
