import FDSN_OZDI_TRANSFER.PreLean.Framework.CXArithmeticRemainders

/-!
# Conditional P-admission arithmetic closure

This module assembles the selected classical-RH CX, the cofinal QQRH
scale representation derived from RH, and the two remaining explicit
arithmetic CX inputs into P-functional annihilation and the OZDI receiver.

The moment family is the concrete canonical von-Mangoldt family.
Moment-to-prime recovery is derived from Dirichlet-series uniqueness.
The final contradiction is restricted to a nonzero minimal relation and
uses the existing FDSN prime-row witness theorem.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure

open FDSNOZDITransfer.PreLean
open CX01OZDI
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.PrimePowerMoments
open FDSNOZDITransfer.PreLean.PrimePowerAdmission
open FDSNOZDITransfer.PreLean.CXArithmeticRemainders

/-- Conditional PFA with the two remaining arithmetic bridge inputs
visible as ordinary theorem parameters. -/
theorem pfa_of_explicit_arithmetic_bridges
    (hRH : ClassicalRH)
    (hMomentAdmission :
      CofinalQQRHToMomentAnnihilation canonicalMomentFamily)
    (hPrimeRows : FDSNOZDIPrimeLift.PrimeRowsIndependent) :
    FunctionalAnnihilation :=
  pfa_of_cofinal_prime_power_control
    hRH
    (cofinalQQRH_of_RH hRH)
    canonicalMomentFamily
    hMomentAdmission
    canonical_moment_annihilation_to_prime_coefficients
    hPrimeRows

/-- Conditional numerical OZDI receiver with both remaining CX
interfaces visible. -/
theorem ozdi_of_explicit_arithmetic_bridges
    (hRH : ClassicalRH)
    (hMomentAdmission :
      CofinalQQRHToMomentAnnihilation canonicalMomentFamily)
    (hPrimeRows : FDSNOZDIPrimeLift.PrimeRowsIndependent) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2
    (pfa_of_explicit_arithmetic_bridges hRH hMomentAdmission hPrimeRows)

/-- Selected-CX conditional PFA. Classical RH is the existing selected
CX; cofinal QQRH is derived from RH, not independently assumed. -/
theorem pfa_of_selected_CX : FunctionalAnnihilation :=
  pfa_of_explicit_arithmetic_bridges
    cx_classicalRH
    cx_cofinalQQRH_to_canonical_moment_annihilation
    cx_ozdi_prime_rows_independent

/-- Named P-admission arithmetic closure for the canonical principal
von-Mangoldt moment family. -/
abbrev P_ADMISSION_ARITHMETIC_CLOSURE : Prop :=
  FunctionalAnnihilation

/-- Conditional P-admission closure from the selected explicit CXs. -/
theorem P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX :
    P_ADMISSION_ARITHMETIC_CLOSURE :=
  pfa_of_selected_CX

/-- Numerical OZDI is the existing structural receiver of PFA. -/
theorem ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE
    (hClosure : P_ADMISSION_ARITHMETIC_CLOSURE) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2 hClosure

/-- Selected-CX conditional OZDI capstone. -/
theorem ozdi_of_selected_CX : _root_.OZDI.Statement :=
  ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE pfa_of_selected_CX

#check pfa_of_explicit_arithmetic_bridges
#check ozdi_of_explicit_arithmetic_bridges
#check pfa_of_selected_CX
#check P_ADMISSION_ARITHMETIC_CLOSURE
#check P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#check ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE
#check ozdi_of_selected_CX

#print axioms pfa_of_explicit_arithmetic_bridges
#print axioms ozdi_of_explicit_arithmetic_bridges
#print axioms pfa_of_selected_CX
#print axioms P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#print axioms ozdi_of_selected_CX

end FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure
