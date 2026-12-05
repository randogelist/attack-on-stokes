import AttackOnTPC.UnifiedTraceCore

set_option autoImplicit false
noncomputable section

open AttackOnTPC.UnifiedTrace

namespace AttackOnTPC.UnifiedTrace.Admitted

/-! Explicit one-axiom conditional architecture check.
The free readout and both old mathematical hypotheses are replaced
by one existential certificate axiom. Under the proven receiving
equivalence this axiom has exactly TPC strength. It is not an
unconditional proof or evidence that AHVRPNT implies TPC. -/

axiom AX_UNIFIED_TPC_CERTIFICATE :
  ∃ A : ℕ → ℝ, UnifiedTraceCertificate A

theorem AXIOMATIC_UNIFIED_GP_GGH_TPC :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  obtain ⟨A, h⟩ := AX_UNIFIED_TPC_CERTIFICATE
  exact UNIFIED_TPC_CONDITIONAL A h

theorem AXIOMATIC_UNIFIED_TPC : TwinPrimeConjecture :=
  AXIOMATIC_UNIFIED_GP_GGH_TPC.2.2

#print axioms UNIFIED_CERTIFICATE_IFF_TWO_INPUTS
#print axioms UNIFIED_GRAM_IFF_TRACE
#print axioms TPC_IFF_EXISTS_UNIFIED_CERTIFICATE
#print axioms AXIOMATIC_UNIFIED_TPC

end AttackOnTPC.UnifiedTrace.Admitted
