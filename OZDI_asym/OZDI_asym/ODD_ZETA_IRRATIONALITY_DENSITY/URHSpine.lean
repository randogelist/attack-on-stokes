import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGamma
import TheEndOfRH.RHOnly

/-!
# A conditional spine into the existing RH-family package

The tagged union contains literal primitive characters, both Hecke
sectors, actual Dedekind continuations, Grand and motivic objects.
The full package also asks for existence of continuations and for Artin
orders. Use those inputs only at their receiving branches.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

/-- After the literal family has been fixed, a line law for its members
does not by itself supply a continuation for every field. -/
theorem literal_all_iff_exists (F : RHFamilyData) (hu : UNIVERSAL_RH (canonicalFamily F)) :
    ALL_FIELD_DEDEKIND_RH ↔ AllDedekindContinuationsExist := by
  constructor
  · intro h K _ _
    exact (h K).1
  · intro e
    exact ALL_FIELD_DEDEKIND_OF_LITERAL e
      (restrictRH (canonicalLiteralDedekindCover literalDirichletFamily (canonicalData F)) hu)

/-- No cyclotomic factorization or upward implication is required for
the Dirichlet leaf. Its cover is an inclusion of the tagged family. -/
theorem canonical_spine (F : RHFamilyData) (hu : UNIVERSAL_RH (canonicalFamily F))
    (e : AllDedekindContinuationsExist)
    (b : BrauerOrderSupply F.finiteHecke F.artin) :
    RHOnlyResults (canonicalFamily F) (canonicalData F) := by
  have ha := (literal_all_iff_exists F hu).mpr e
  have hg := ALL_FIELD_TO_GALOIS ha
  have hf : FINITE_HECKE_GRH F.finiteHecke :=
    restrictRH (canonicalFiniteHeckeCover literalDirichletFamily (canonicalData F)) hu
  have hd := DIRICHLET_GRH_OF_UNIVERSAL_COVER (canonicalFamily F)
    (canonicalDirichletCover literalDirichletFamily (canonicalData F)) hu
  exact {
    universal := hu
    grand := restrictRH (canonicalGrandCover literalDirichletFamily (canonicalData F)) hu
    generalHecke := restrictRH
      (canonicalGeneralHeckeCover literalDirichletFamily (canonicalData F)) hu
    representedDedekind := restrictRH
      (canonicalLiteralDedekindCover literalDirichletFamily (canonicalData F)) hu
    allFieldDedekind := ha
    galoisDedekind := hg
    abelianDedekind := GALOIS_TO_ABELIAN hg
    finiteHecke := hf
    artin := FINITE_HECKE_TO_ARTIN F.finiteHecke F.artin b hf
    dirichlet := hd
    character := fun _ _ χ hp => DIRICHLET_TO_CHARACTER hd χ hp
    riemann := DIRICHLET_TO_RIEMANN hd
    motivic := restrictRH (canonicalMotivicCover literalDirichletFamily (canonicalData F)) hu }

/-- Exact cost of assembling the RH-only package given the signed-order
provider. The reverse projection uses the actual existence field. -/
theorem canonical_spine_iff (F : RHFamilyData)
    (b : BrauerOrderSupply F.finiteHecke F.artin) :
    RHOnlyResults (canonicalFamily F) (canonicalData F) ↔
      AllDedekindContinuationsExist ∧ UNIVERSAL_RH (canonicalFamily F) := by
  constructor
  · intro h
    exact ⟨(literal_all_iff_exists F h.universal).mp h.allFieldDedekind,h.universal⟩
  · rintro ⟨e,hu⟩
    exact canonical_spine F hu e b

/-- No motivic-to-Grand cover is used by this two-sector version. -/
theorem selected_spine_iff_primes (C : DownwardProviders selectedFamilies)
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero) :
    RHOnlyResults selectedUniversal selectedFamilies ↔
      AllDedekindContinuationsExist ∧ PrimeTests G ∧ PrimeTests M :=
  (canonical_spine_iff selectedFamilies b).trans
    (and_congr Iff.rfl (selected_iff_prime C G M))

theorem selected_spine_of_factors (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i))
    (ident : G.prime = selectedFamilies.grand.primeStatistic)
    (grand : ∀ i, FactorBound (A i).factor (selectedFamilies.grand.primeStatistic i))
    (motivic : FactorTests M B)
    (e : AllDedekindContinuationsExist)
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin) :
    RHOnlyResults selectedUniversal selectedFamilies :=
  canonical_spine selectedFamilies (selected_urh_of_factors C G M A B ident grand motivic) e b

/-- With the extra motivic cover, only one family of prime inequalities
survives. Retain existence explicitly on the right. -/
theorem selected_spine_iff_gamma (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin)
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : selectedFamilies.grand.Datum → GammaData)
    (expansion : ∀ i, GammaExpansion (G.data i) (A i)) :
    RHOnlyResults selectedUniversal selectedFamilies ↔
      AllDedekindContinuationsExist ∧
        ∀ i, FactorBound (A i).factor (selectedFamilies.grand.primeStatistic i) :=
  (canonical_spine_iff selectedFamilies b).trans
    (and_congr Iff.rfl (selected_urh_iff_gamma C cover E ident dec A expansion))

#print axioms literal_all_iff_exists
#print axioms canonical_spine
#print axioms canonical_spine_iff
#print axioms canonical_iff_gamma
#print axioms selected_urh_iff_gamma
#print axioms selected_spine_iff_primes
#print axioms selected_spine_of_factors
#print axioms selected_spine_iff_gamma

end Secondgen.Admission.OddURH

end
