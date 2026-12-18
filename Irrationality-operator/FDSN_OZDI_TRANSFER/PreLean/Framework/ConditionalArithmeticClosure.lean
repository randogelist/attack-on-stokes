import FDSN_OZDI_TRANSFER.PreLean.Framework.CXArithmeticRemainders

/-!
# Conditional P-admission arithmetic closure

This module assembles the selected classical-RH CX, the derived cofinal
QQRH scale representation, and the three explicitly registered arithmetic
bridge CXs into P-functional annihilation and the OZDI receiver.

The theorem is conditional. It does not prove or conceal the CX inputs.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure

open FDSNOZDITransfer.PreLean
open CX01OZDI
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.PrimePowerMoments
open FDSNOZDITransfer.PreLean.PrimePowerAdmission
open FDSNOZDITransfer.PreLean.CXArithmeticRemainders

/-- Conditional PFA with all unresolved arithmetic bridges exposed as
ordinary theorem parameters. -/
theorem pfa_of_explicit_arithmetic_bridges
    (hRH : ClassicalRH)
    (M : PrincipalMomentFamily)
    (hMomentAdmission : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    FunctionalAnnihilation :=
  pfa_of_cofinal_prime_power_control
    hRH
    (cofinalQQRH_of_RH hRH)
    M
    hMomentAdmission
    hMomentRecovery
    hPrimeSeparation

/-- Conditional numerical OZDI receiver with every non-RH remainder
visible as a theorem argument. -/
theorem ozdi_of_explicit_arithmetic_bridges
    (hRH : ClassicalRH)
    (M : PrincipalMomentFamily)
    (hMomentAdmission : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2
    (pfa_of_explicit_arithmetic_bridges
      hRH M hMomentAdmission hMomentRecovery hPrimeSeparation)

/-- Selected-CX conditional PFA. The only RH input is the existing
cx_classicalRH; cofinal QQRH is derived from it, not separately assumed. -/
theorem pfa_of_selected_CX
    (M : PrincipalMomentFamily) :
    FunctionalAnnihilation :=
  pfa_of_explicit_arithmetic_bridges
    cx_classicalRH
    M
    (cx_cofinalQQRH_to_moment_annihilation M)
    (cx_moment_annihilation_to_prime_coefficients M)
    cx_prime_coefficient_separation


/-- Canonical named target: P-functional arithmetic closure for the
selected principal moment family. -/
abbrev P_ADMISSION_ARITHMETIC_CLOSURE
    (M : PrincipalMomentFamily) : Prop :=
  FunctionalAnnihilation

/-- The named P-admission closure follows conditionally from the three
explicit arithmetic bridge inputs and classical RH. -/
theorem P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
    (M : PrincipalMomentFamily) :
    P_ADMISSION_ARITHMETIC_CLOSURE M :=
  pfa_of_selected_CX M

/-- Numerical OZDI is the existing structural receiver of the named
P-admission arithmetic closure. -/
theorem ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE
    (M : PrincipalMomentFamily)
    (hClosure : P_ADMISSION_ARITHMETIC_CLOSURE M) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2 hClosure

/-- Selected-CX conditional arithmetic closure: universal odd-zeta
algebraic independence follows from the explicitly listed CX inputs. -/
theorem ozdi_of_selected_CX
    (M : PrincipalMomentFamily) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2 (pfa_of_selected_CX M)

#check pfa_of_explicit_arithmetic_bridges
#check ozdi_of_explicit_arithmetic_bridges
#check pfa_of_selected_CX
#check ozdi_of_selected_CX
#check P_ADMISSION_ARITHMETIC_CLOSURE
#check P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#check ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE

#print axioms pfa_of_explicit_arithmetic_bridges
#print axioms ozdi_of_explicit_arithmetic_bridges
#print axioms pfa_of_selected_CX
#print axioms ozdi_of_selected_CX
#print axioms P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#print axioms ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE

end FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure
