import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.SelectedSix
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHXi
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.Spine.Primitive
import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

/-! Specialize the principal AHVRPNT route to the frozen six conclusions.
The extension, matching and coverage data remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTSelected
open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open scoped Topology

variable {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
  {H : PrincipalAHVR} {P : PrincipalAHVRPNT}

theorem grand (E : AHVRPNTFamilyExtension G H P) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH18 selectedFamilies.grand :=
  (CanonicalProviders.selected_reductions hu).2.2.2.mpr ⟨E.principalIndex⟩

theorem principal_trace (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic) (φ : TestFunction) :
    Tendsto (fun X => selectedFamilies.grand.primeStatistic E.principalIndex X φ) atTop
      (𝓝 (∫ t : ℝ, φ t ∂(criticalTraceMeasure (G.data E.principalIndex)))) := by
  rw [← ident]
  exact AHVRPNT_PRINCIPAL_RECONSTRUCTION E φ

theorem hecke_zero
    (D : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked) :
    ∃ (s : ℂ) (L : selectedFamilies.hecke.Object),
      InCriticalStrip s ∧ riemannZeta s = 0 ∧ selectedFamilies.hecke.value L s = 0 := by
  obtain ⟨s,hs,hz⟩ := O04.zeta_zero_in_strip
  let d := DedekindDegreeOne.continuation (K := ℚ) (by simp)
  have he : (dedekindMarked literalDedekindFamily).nontrivialZero d.toLiteralValue s :=
    (show InCriticalStrip s ∧ d.value s = 0 from ⟨hs,hz⟩)
  obtain ⟨L,hL⟩ := D d.toLiteralValue s he
  change InCriticalStrip s ∧ selectedFamilies.hecke.value L s = 0 at hL
  exact ⟨s,L,hs,hz,hL.2⟩

theorem marked
    (D : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (J : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand)) :
    ∃ (s : ℂ) (L : selectedFamilies.hecke.Object) (M : selectedFamilies.grand.Datum),
      InCriticalStrip s ∧ riemannZeta s = 0 ∧ selectedFamilies.hecke.value L s = 0 ∧
        selectedFamilies.grand.nontrivialZero M s := by
  obtain ⟨s,L,hs,hz,hL⟩ := hecke_zero D
  obtain ⟨M,hM⟩ := J L s (show InCriticalStrip s ∧ selectedFamilies.hecke.value L s = 0 from
    ⟨hs,hL⟩)
  exact ⟨s,L,M,hs,hz,hL,hM⟩

theorem pair (C : DownwardProviders selectedFamilies) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand := by
  obtain ⟨_,L,M,_⟩ := marked C.dedekind C.hecke
  have h := CanonicalProviders.selected_reductions hu
  exact ⟨h.2.2.1.mpr ⟨L⟩, h.2.2.2.mpr ⟨M⟩⟩

/-- Only one local packet, in the finite sector. The other two witnesses
come from the literal Dedekind cover and the matched principal index. -/
theorem six {s : ℂ} (h : SelectedRealization.SelectedSix.RemainingFields)
    (pkt : DedekindPackets.Packet selectedFamilies.finiteHecke riemannZeta s)
    (D : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (E : AHVRPNTFamilyExtension G H P) (hu : UNIVERSAL_RH selectedUniversal) :
    (CX_RH03 ∧ CX_RH04 ∧ CX_RH05) ∧ CX_RH06 selectedFamilies.finiteHecke ∧
      CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand := by
  obtain ⟨_,L,_⟩ := hecke_zero D
  exact ⟨SelectedRealization.SelectedSix.fields h hu,
    DedekindVarying.selected_finite DedekindVarying.zeta_agrees
      DedekindVarying.zeta_meromorphic pkt hu,
    (CanonicalProviders.selected_reductions hu).2.2.1.mpr ⟨L⟩, grand E hu⟩

theorem six_of_bounds {s : ℂ} (h : SelectedRealization.SelectedSix.RemainingFields)
    (pkt : DedekindPackets.Packet selectedFamilies.finiteHecke riemannZeta s)
    (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0)
    (bounds : ∀ i, ∀ h : i ≠ E.principalIndex,
        FactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i)) :
    (CX_RH03 ∧ CX_RH04 ∧ CX_RH05) ∧ CX_RH06 selectedFamilies.finiteHecke ∧
      CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand :=
  six h pkt C.dedekind E ((selected_urh_iff_xi C cover E ident dec A xi).mpr bounds)

#print axioms grand
#print axioms principal_trace
#print axioms hecke_zero
#print axioms marked
#print axioms pair
#print axioms six
#print axioms six_of_bounds
end Secondgen.Admission.OddURH.AHVRPNTSelected
