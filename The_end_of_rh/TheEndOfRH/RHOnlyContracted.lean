import TheEndOfRH.RHOnly
import DedekindRH.ResearchDownwards
import DedekindRH.ResearchLiteral

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.ResearchAxioms

open LanglandsAssembly
open TheEndOfRH
open TheEndOfRH.RHAxioms

/-- Contracted full-tree receiver on the same fixed tagged Universal
family. The upper branches use direct, constructed zero coverage.
The lower branch is derived independently of Universal RH from the
Dedekind research root. RHAX01, RHAX02 and RHAX03 are not imported.

The original edge-based Universal-root assembly remains separately
available; this theorem does not prove its retired coverage premises
or derive upper RH from Dedekind RH. -/
theorem RH_DOWNWARDS_CHAIN_CONTRACTED
    (h : UNIVERSAL_RH selectedUniversal) :
    RHOnlyResults selectedUniversal selectedFamilies := by
  have lower := RE_DEDEKIND_RH_DOWNWARDS_CLOSURE
  exact {
    universal := h
    grand := UNIVERSAL_TO_GRAND selectedUniversal selectedFamilies.grand
      selectedGrandEmbedding h
    generalHecke := restrictRH
      (canonicalGeneralHeckeCover literalDirichletFamily selectedFamilies) h
    representedDedekind := lower.representedDedekind
    allFieldDedekind := lower.allFieldDedekind
    galoisDedekind := lower.galoisDedekind
    abelianDedekind := lower.abelianDedekind
    finiteHecke := lower.finiteHecke
    artin := lower.artin
    dirichlet := lower.dirichlet
    character := lower.character
    riemann := lower.riemann
    motivic := UNIVERSAL_TO_MOTIVIC selectedUniversal
      selectedFamilies.motivic selectedMotivicCover h }

end TheEndOfRH.ResearchAxioms
