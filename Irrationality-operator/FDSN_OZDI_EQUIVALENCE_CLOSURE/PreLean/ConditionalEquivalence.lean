import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN germ ↔ PFA ↔ OZDI theorem

The FDSN endpoint here is rational algebraic independence of the
selected analytic germs. FDSP2 supplies the stronger complex germ
independence, hence this rational endpoint.

The only missing specialization input is faithful point evaluation:
a polynomial relation at the numerical point must lift to a relation
of germs. Germ relations descend to the point by analytic identity
transfer on the common continuation domain.

This module composes that condition with the previously checked
OZDI ↔ FunctionalAnnihilation receiver.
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
independence is equivalent to numerical OZDI. -/
theorem fdsnGerm_iff_OZDI_under_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    FDSNGermEndpoint K f ↔ OZDI.Statement :=
  fdsnGerm_iff_OZDI K f x hCX

/-- Main requested result: CONDITION implies both adjacent
biconditionals FDSN germs ↔ PFA and PFA ↔ OZDI. -/
theorem conditional_FDSN_PFA_OZDI_equivalence
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    (FDSNGermEndpoint K f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact (fdsnGerm_iff_OZDI_under_CX K f x hCX).trans
      numericalOZDI_iff_PFA
  · exact numericalOZDI_iff_PFA.symm

/-- Compact chained form: germ independence is equivalent to the
conjunction of PFA and numerical OZDI. -/
theorem conditional_FDSN_iff_PFA_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    FDSNGermEndpoint K f ↔
      CX01OZDI.FunctionalAnnihilation ∧ OZDI.Statement := by
  constructor
  · intro hF
    have hPFA :=
      (conditional_FDSN_PFA_OZDI_equivalence K f x hCX).1.mp hF
    exact ⟨hPFA, (numericalOZDI_iff_PFA).mp hPFA⟩
  · rintro ⟨hPFA, _hOZDI⟩
    exact (conditional_FDSN_PFA_OZDI_equivalence K f x hCX).1.mpr hPFA

end FDSNOZDIFaithfulSpecialization
