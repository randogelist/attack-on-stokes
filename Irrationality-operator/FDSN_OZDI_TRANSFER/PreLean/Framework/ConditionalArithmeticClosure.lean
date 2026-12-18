import FDSN_OZDI_TRANSFER.PreLean.Framework.CXArithmeticRemainders

/-!
# Conditional P-admission arithmetic closure

The theorem uses the existing numerical OZDI ↔ P-functional equivalence.
The two unresolved arithmetic remainders remain explicit CX assumptions.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.CXArithmeticRemainders
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSNOZDIPrimeLift
open CX01OZDI

/-- Conditional OZDI with the RH-to-moment and prime-row inputs explicit. -/
theorem ozdi_of_explicit_arithmetic_bridges
    (hRH : ClassicalRH)
    (hMomentAdmission :
      ClassicalRH → RelationImpliesMomentAnnihilation canonicalMomentData)
    (hPrimeRows : PrimeRowsIndependent) :
    _root_.OZDI.Statement :=
  ozdi_of_relation_moment_admission
    hPrimeRows canonicalMomentData canonicalMomentReconstruction
    (hMomentAdmission hRH)

/-- Conditional P-functional annihilation from the two explicit
arithmetic bridges and the selected classical-RH CX. -/
theorem pfa_of_selected_CX : FunctionalAnnihilation :=
  (ozdi_iff_functionalAnnihilation).1
    (ozdi_of_explicit_arithmetic_bridges
      cx_classicalRH
      (cx_rh_to_canonical_moment_annihilation cx_classicalRH)
      cx_ozdi_prime_rows_independent)

/-- Named P-admission arithmetic closure for the canonical moment family. -/
abbrev P_ADMISSION_ARITHMETIC_CLOSURE : Prop :=
  FunctionalAnnihilation

/-- Selected-CX conditional P-admission capstone. -/
theorem P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX :
    P_ADMISSION_ARITHMETIC_CLOSURE :=
  pfa_of_selected_CX

/-- Numerical OZDI receiver for the named P-admission closure. -/
theorem ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE
    (hClosure : P_ADMISSION_ARITHMETIC_CLOSURE) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2 hClosure

/-- Selected-CX conditional OZDI capstone. -/
theorem ozdi_of_selected_CX : _root_.OZDI.Statement :=
  ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE pfa_of_selected_CX

#check ozdi_of_explicit_arithmetic_bridges
#check pfa_of_selected_CX
#check P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#check ozdi_of_P_ADMISSION_ARITHMETIC_CLOSURE
#check ozdi_of_selected_CX

#print axioms pfa_of_selected_CX
#print axioms P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX
#print axioms ozdi_of_selected_CX

end FDSNOZDITransfer.PreLean.ConditionalArithmeticClosure
