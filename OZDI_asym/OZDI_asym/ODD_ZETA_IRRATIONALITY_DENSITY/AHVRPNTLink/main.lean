import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTLink.Spine.Packets
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTPrincipalZero
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTCalibration

/-! Conditional interface to eleven literature predicates. Extracting the two tests
from the bundle uses the URH component of RH22 and the separate
regularity component RH08. No existence of the Artin model, extension, coverage
maps or field data is inferred by this equivalence. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTLink
open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open DirichletAllLevels ProviderRH08 AHVRPNTAtoms AHVRPNTLocal

structure Results (A : ArtinHolomorphyData) : Prop where
  rh01 : CX_RH01
  rh02 : CX_RH02
  rh03 : CX_RH03
  rh04 : CX_RH04
  rh05 : CX_RH05
  rh06 : CX_RH06 selectedFamilies.finiteHecke
  rh07 : CX_RH07 selectedFamilies.artin
  rh08 : CX_RH08 A
  rh10 : CX_RH10 selectedFamilies.hecke
  rh18 : CX_RH18 selectedFamilies.grand
  rh22 : CX_RH22 selectedUniversal

variable {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}
  {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
  {H : PrincipalAHVR} {s : ℂ}

/-- Return the existing regularity provider directly from the signed
moment test. The construction is independent of the choice of root. -/
def artinProvider {F : RHFamilyData} (U : UniversalCompletedLFamily)
    (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i))
    (ht : AHVRPNTArtin.Pass D P moments) : ArtinRegularitySupply U A :=
  ArtinProviders.ofEntire U ((artin D P hx).2.mpr ht)

theorem results_iff (hf : Fields)
    (pkt : DedekindPackets.Packet selectedFamilies.finiteHecke riemannZeta s)
    (C : DownwardProviders selectedFamilies)
    (D : Realization selectedFamilies A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i)) :
    Results A ↔ UNIVERSAL_RH selectedUniversal ∧ AHVRPNTArtin.Pass D P moments := by
  obtain ⟨h7,h8⟩ := artin D P hx
  constructor
  · intro h
    exact ⟨h.rh22.2, h8.mp h.rh08⟩
  · rintro ⟨hu,ht⟩
    obtain ⟨h1,h2,h22⟩ := CanonicalProviders.selected_direct hu
    obtain ⟨h3,h4,h5⟩ := three hf hu
    obtain ⟨h10,h18⟩ := AHVRPNTSelected.pair C hu
    have h6 := DedekindVarying.selected_finite DedekindVarying.zeta_agrees
      DedekindVarying.zeta_meromorphic pkt hu
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8.mpr ht,h10,h18,h22⟩

/-- At the matched xi germ only the other factor bounds and the signed
Artin tests remain on the right. All structural arguments are retained. -/
theorem main (hf : Fields)
    (pkt : DedekindPackets.Packet selectedFamilies.finiteHecke riemannZeta s)
    (C : DownwardProviders selectedFamilies)
    (D : Realization selectedFamilies A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i))
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (T : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0) :
    Results A ↔
      (∀ i, ∀ h : i ≠ E.principalIndex,
        FactorBound (T i h).factor (selectedFamilies.grand.primeStatistic i)) ∧
        AHVRPNTArtin.Pass D P moments :=
  (results_iff hf pkt C D P hx).trans
    (and_congr (selected_urh_iff_xi C cover E ident dec T xi) Iff.rfl)

#print axioms artinProvider
#print axioms results_iff
#print axioms main
#print axioms AHVRPNTCalibration.principal
#print axioms AHVRPNTCalibration.interchange
#print axioms AHVRPNTPrincipalZero.selected
#print axioms AHVRPNTTest.criterion
#print axioms AHVRPNTArtin.both
#print axioms AHVRPNTDedekind.field
#print axioms continuation
end Secondgen.Admission.OddURH.AHVRPNTLink
