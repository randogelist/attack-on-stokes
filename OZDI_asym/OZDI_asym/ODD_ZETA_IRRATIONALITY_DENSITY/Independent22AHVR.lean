import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTLink.main
import TheEndOfRH.LiteratureRH.Descent.ProviderRH21
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH03.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH04.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH05.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH06.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH07.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH08.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH10.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH18.main
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH21.main

/-! Optional applications of the individual gap interfaces. The gap
constructors below take no proofs of other numbered statements. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.Independent22AHVR
open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open TheEndOfRH.LiteratureRH.Descent.Independent22
open DirichletAllLevels ProviderRH08 AHVRPNTAtoms AHVRPNTLocal

/-- Only fields left over after degree one and the twisted product
construction need a new packet. -/
theorem continuation {K : Type} [Field K] [NumberField K]
    (h : DedekindResidual.Residual K → AHVRPNTLink.DirichletRoute K) :
    Nonempty (DedekindContinuation K) :=
  DedekindResidual.reduce.mpr fun k =>
    DedekindResidual.left_iff.mpr (AHVRPNTLink.continuation (h k))

theorem rh03 (h : ∀ (K : Type) [Field K] [NumberField K],
    NumberField.IsTotallyReal K → DedekindResidual.Residual K →
      AHVRPNTLink.DirichletRoute K) : RH03.Gap :=
  fun K _ _ hk => continuation (h K hk)

theorem rh04 (h : ∀ (K : Type) [Field K] [NumberField K],
    NumberField.IsCMField K → DedekindResidual.Residual K →
      AHVRPNTLink.DirichletRoute K) : RH04.Gap :=
  fun K _ _ hk => continuation (h K hk)

theorem rh05 (h : ∀ (K : Type) [Field K] [NumberField K],
    DedekindResidual.Residual K → AHVRPNTLink.DirichletRoute K) : RH05.Gap :=
  fun K _ _ => continuation (h K)

theorem rh06 {s : ℂ}
    (p : DedekindPackets.Packet selectedFamilies.finiteHecke riemannZeta s) : RH06.Gap := by
  obtain ⟨L,_⟩ := DedekindVarying.rational p
  exact ⟨L⟩

variable {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

/-- Only a meromorphic readout and an Artin object are needed here.
The factors can have arbitrary Dirichlet level. No moment test is used. -/
theorem rh07 (R : NativeArtinOrderReadout selectedFamilies.artin B)
    (w : Nonempty selectedFamilies.artin.Object)
    (P : BrauerGermFactorization allLevels B) : RH07.Gap := by
  classical
  refine ⟨w, ?_⟩
  intro L s hs hn
  by_contra h
  apply hn
  let b := ProviderRH07.brauer P R
  rw [b.signed_identity L s hs]
  apply Finset.sum_eq_zero
  intro i _
  have ho : b.heckeOrder (b.factor L i) s = 0 := by
    by_contra hne
    exact h ((DirichletAllLevels.provider selectedFamilies).cover (b.factor L i) s
      (show InCriticalStrip s ∧ allLevels.value (b.factor L i) s = 0 from
        ⟨hs,b.order_readout (b.factor L i) s hs hne⟩))
  rw [ho, mul_zero]

theorem rh08 {F : RHFamilyData}
    (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i))
    (ht : AHVRPNTArtin.Pass D P moments) : RH08.Gap A :=
  ⟨AHVRPNTLink.artinProvider selectedUniversal D P hx ht⟩

theorem rh08_iff {F : RHFamilyData} (hu : UNIVERSAL_RH selectedUniversal)
    (D : Realization F A B) (P : BrauerGermFactorization allLevels B)
    (hx : ∀ L, A.irreducibleNontrivial L → ∀ i,
      Expansion (AHVRPNTOrders.factors D.readout P (D.index L) i)) :
    RH08.Gap A ↔ AHVRPNTArtin.Pass D P moments :=
  ⟨fun h => (AHVRPNTLink.artin D P hx).2.mp (RH08.main A hu h), rh08 D P hx⟩

theorem rh10
    (D : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked) :
    RH10.Gap := by
  obtain ⟨_,L,_⟩ := AHVRPNTSelected.hecke_zero D
  exact ⟨L⟩

theorem rh18 {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P) : RH18.Gap :=
  ⟨E.principalIndex⟩

/-- The selected root already has a marked zero. No assumptions on
Artin data, Hecke sectors or Frobenius geometry enter this argument. -/
theorem marked :
    ∃ (M : selectedUniversal.Object) (z : ℂ), selectedUniversal.nontrivialZero M z := by
  obtain ⟨d,z,hs,hz⟩ := O04.primitive_zero
  obtain ⟨M,hM⟩ := canonicalDirichletCover literalDirichletFamily selectedFamilies d z
    (show InCriticalStrip z ∧ d.value z = 0 from ⟨hs,hz⟩)
  exact ⟨M,z,hM⟩

/-- Under selected URH the abstract spectral cover is exactly as strong
as the squared norm law. The carrier and the norm law are still required. -/
theorem rh21_iff (W : WeilFamily) (hu : UNIVERSAL_RH selectedUniversal) :
    RH21.Gap W ↔ ProviderRH21.Squared W := by
  refine ⟨fun h => ProviderRH21.descent.mp (RH21.main W hu h), ?_⟩
  intro p
  obtain ⟨M,z,hz⟩ := marked
  exact ProviderRH21.provider (U := selectedUniversal) p M z hz (hu M z hz)

#print axioms continuation
#print axioms rh03
#print axioms rh04
#print axioms rh05
#print axioms rh06
#print axioms rh07
#print axioms rh08
#print axioms rh08_iff
#print axioms rh10
#print axioms rh18
#print axioms marked
#print axioms rh21_iff
end Secondgen.Admission.OddURH.Independent22AHVR
