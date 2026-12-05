import LanglandsAssembly.PublishedTRCMDedekindAdapter

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open PotentiallyATierableGrandRHClosure
open PublishedTRCMDedekindAdapter

/-- The two literature endpoints close the explicit TR/CM union. -/
example :
    DEDEKIND_RH (trcmFamily publishedEndpointPackage) :=
  trcmFamily_dedekindRH publishedEndpointPackage

/-- The explicit matching adapter supplies the current selected Dedekind input. -/
example : DEDEKIND_RH selectedDedekindFamily :=
  PUBLISHED_TRCM_SUPPLIES_SELECTED_DEDEKIND_RH

/-- The supplied current input enters the already verified GrandRH capstone. -/
example : GRAND_RH_PLUS selectedLanglandsFamily :=
  LITERATURE_CONDITIONAL_TRCM_GRAND_RH_PLUS

/-
The generic sum-family and transport proofs should contain no project-specific
axiom.  The selected endpoints must expose the literature package and family
matching adapter; the final capstone additionally exposes the existing Cayley
and positive-reduction condition packages.
-/
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.trcmFamily_dedekindRH
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.dedekindRH_of_zeroPreservingEmbedding
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.publishedEndpoints_supply
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.publishedEndpointPackage
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.selectedFamilyToPublishedTRCM
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.PUBLISHED_TRCM_SUPPLIES_SELECTED_DEDEKIND_RH
#print axioms LanglandsAssembly.PublishedTRCMDedekindAdapter.LITERATURE_CONDITIONAL_TRCM_GRAND_RH_PLUS

end LanglandsAssembly
