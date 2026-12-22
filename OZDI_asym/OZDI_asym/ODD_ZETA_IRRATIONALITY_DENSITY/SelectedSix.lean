import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.ClassRowContinuation
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.SelectedRationalRows
import TheEndOfRH.LiteratureRH.Descent.DedekindVarying

/-! Six unchanged selected conclusions. The field input may vary with the
field. Separate rational data are used for the carriers, without assuming
the existence of any object in the frozen families as a standalone axiom. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.SelectedRealization.SelectedSix
open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open DedekindPackets DedekindVarying WX02.ClassTest.Continuation

def Route (K : Type) [Field K] [NumberField K] : Prop :=
  Cofinal selectedFamilies.hecke K ∨
    ∃ f : ℂ → ℂ, DedekindEdge.Agrees K f ∧ (∀ s, MeromorphicAt f s) ∧
      DedekindGamma.Equation K f ∧ ∃ R : DedekindPackets.Rows selectedFamilies.finiteHecke f,
        Balance R

def RemainingFields : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], DedekindResidual.Residual K → Route K

theorem fields (h : RemainingFields) (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH03 ∧ CX_RH04 ∧ CX_RH05 := by
  refine CanonicalProviders.selected_dedekind ?_ hu
  intro K fld nf
  apply DedekindResidual.reduce.mpr
  intro hK
  apply DedekindResidual.left_iff.mpr
  rcases h K hK with hc | ⟨f, he, hm, eq, R, hb⟩
  · exact exists_of_cofinal hc
  · exact (DedekindPackets.finite he hm eq selectedFamilies R hb hu).1

/-- Only one local presentation in each Hecke sector is used. Even the
lift is needed only for a varying factor in the general presentation. -/
theorem carriers {s z : ℂ} (P : Packet selectedFamilies.finiteHecke riemannZeta s)
    (Q : Packet selectedFamilies.hecke riemannZeta z)
    (h : ∀ L, Occurs Q L → ¬ ConstantNear z (selectedFamilies.hecke.value L) →
      ∃ A : Completions, Nonempty (Lift A L))
    (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH06 selectedFamilies.finiteHecke ∧ CX_RH10 selectedFamilies.hecke ∧
      CX_RH18 selectedFamilies.grand := by
  refine ⟨DedekindVarying.selected_finite zeta_agrees zeta_meromorphic P hu,
    DedekindVarying.selected_general zeta_agrees zeta_meromorphic Q ?_ hu⟩
  intro L hL hv
  obtain ⟨A, ⟨r⟩⟩ := h L hL hv
  exact ⟨r.g⟩

theorem six {s z : ℂ} (h : RemainingFields)
    (P : Packet selectedFamilies.finiteHecke riemannZeta s)
    (Q : Packet selectedFamilies.hecke riemannZeta z)
    (lift : ∀ L, Occurs Q L → ¬ ConstantNear z (selectedFamilies.hecke.value L) →
      ∃ A : Completions, Nonempty (Lift A L))
    (hu : UNIVERSAL_RH selectedUniversal) :
    (CX_RH03 ∧ CX_RH04 ∧ CX_RH05) ∧ CX_RH06 selectedFamilies.finiteHecke ∧
      CX_RH10 selectedFamilies.hecke ∧ CX_RH18 selectedFamilies.grand :=
  ⟨fields h hu, carriers P Q lift hu⟩

#print axioms fields
#print axioms carriers
#print axioms six
end Secondgen.Admission.OddURH.SelectedRealization.SelectedSix
