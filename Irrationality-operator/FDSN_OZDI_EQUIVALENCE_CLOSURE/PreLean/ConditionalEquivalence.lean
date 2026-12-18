import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN germ ↔ PFA ↔ OZDI theorem

The FDSN endpoint here is rational algebraic independence of the
selected right-half-plane analytic germs. FDSP2 supplies this
unconditionally for the chosen odd-shift slice.

The remaining CX is faithful specialization from those germs to
the finite numerical OZDI tuple. The existing native-work-passed
receiver supplies OZDI ↔ FunctionalAnnihilation.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

variable {ι : Type*}
variable (K : Type*) [CommRing K] [Algebra ℚ K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- Existing numerical receiver equivalence. -/
theorem numericalOZDI_iff_PFA :
    OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

/-- Under faithful point-specialization, rational FDSN germ
independence is equivalent to P-functional annihilation. -/
theorem rationalFDSN_iff_PFA_under_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    RationalGermEndpoint K f ↔ CX01OZDI.FunctionalAnnihilation :=
  (rationalGerm_iff_OZDI K f x hCX).trans numericalOZDI_iff_PFA

/-- Main conditional equivalence: rational FDSN germ independence
iff PFA iff numerical OZDI. -/
theorem conditional_FDSN_PFA_OZDI_equivalence
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    (RationalGermEndpoint K f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact rationalFDSN_iff_PFA_under_CX K f x hCX
  · exact numericalOZDI_iff_PFA.symm

/-- Compact chained form of the same conditional equivalence. -/
theorem conditional_FDSN_iff_PFA_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    RationalGermEndpoint K f ↔
      CX01OZDI.FunctionalAnnihilation ∧ OZDI.Statement := by
  constructor
  · intro hF
    have hPFA :=
      (conditional_FDSN_PFA_OZDI_equivalence K f x hCX).1.mp hF
    exact ⟨hPFA, (numericalOZDI_iff_PFA).mpr hPFA⟩
  · rintro ⟨hPFA, _hOZDI⟩
    exact (conditional_FDSN_PFA_OZDI_equivalence K f x hCX).1.mpr hPFA

end FDSNOZDIFaithfulSpecialization
