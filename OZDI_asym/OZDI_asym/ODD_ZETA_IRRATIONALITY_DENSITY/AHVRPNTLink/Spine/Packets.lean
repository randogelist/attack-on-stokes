import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTArtin
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTDedekind
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTLocal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTSelected

/-! Local expansions suffice in both uses of the same signed test. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTLink
open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open DirichletAllLevels ProviderRH08 AHVRPNTAtoms AHVRPNTLocal
open SelectedRealization.SelectedSix WX02.ClassTest.Continuation

/-- Artin holomorphy is exactly the prime-moment test in the represented
sector. The signed zero-line statement already follows from the packet. -/
theorem artin {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}
    (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i)) :
    CX_RH07 F.artin ∧ (CX_RH08 A ↔ AHVRPNTArtin.Pass D P moments) :=
  AHVRPNTArtin.packet D P (r := moments) (fun L hL => AHVRPNTLocal.packet _ (hx L hL))

/-- A new alternative for an individual field. -/
def DirichletRoute (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, DedekindEdge.Agrees K f ∧ (∀ s, MeromorphicAt f s) ∧
    DedekindGamma.Equation K f ∧ ∃ R : DedekindPackets.Rows allLevels f,
      (∀ z hl hr i, Expansion (AHVRPNTDedekind.factors (R z hl hr) i)) ∧
      AHVRPNTDedekind.Checks R moments

/-- This construction does not use a line law for the selected families. -/
theorem continuation {K : Type} [Field K] [NumberField K] (h : DirichletRoute K) :
    Nonempty (DedekindContinuation K) := by
  obtain ⟨f,e,hm,eq,R,hx,ht⟩ := h
  have hb := AHVRPNTDedekind.balance R
    (fun z hl hr => AHVRPNTLocal.packet _ (hx z hl hr)) ht
  have hh := (DedekindPackets.balance_iff DirichletProductTransfer.cover.cover
    hm R literal_dirichlet_line).mp hb
  exact ⟨DedekindGamma.continuation e hm eq hh⟩

def Fields : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], DedekindResidual.Residual K →
    Route K ∨ DirichletRoute K

theorem three (h : Fields) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH03 ∧ CX_RH04 ∧ CX_RH05 := by
  refine CanonicalProviders.selected_dedekind ?_ hu
  intro K fld nf
  apply DedekindResidual.reduce.mpr
  intro hK
  apply DedekindResidual.left_iff.mpr
  rcases h K hK with (hc | ⟨f, he, hm, eq, R, hb⟩) | hd
  · exact exists_of_cofinal hc
  · exact (DedekindPackets.finite he hm eq selectedFamilies R hb hu).1
  · exact continuation hd

#print axioms artin
#print axioms continuation
#print axioms three
end Secondgen.Admission.OddURH.AHVRPNTLink
