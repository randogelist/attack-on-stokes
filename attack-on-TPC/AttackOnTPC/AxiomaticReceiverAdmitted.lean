import AttackOnTPC.AxiomaticReceiver

set_option autoImplicit false
noncomputable section

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.AxiomaticReceiver

namespace AttackOnTPC.AxiomaticReceiver.Admitted

/-! CONDITIONAL ARCHITECTURE ONLY (DUMMY/SOFT INVESTIGATION).
These are the downstream analytic receiving statements, not claimed native
derivations of the original AX01/AX02. The full proof target is separate. -/

abbrev principal : DirichletCharacter ℂ 1 := 1

/-- A1: the outer compact cutoff limit, replacing the unverified native
derivation from AnchorSummable. -/
axiom A1_ORDERED_CUTOFF_LIMIT : AnchorCutoffLimit principal

/-- A2: the normalized readout limit, replacing the unverified native
derivation from AnchorWindowIdentity. -/
axiom A2_FIXED_ANCHOR_RATIO_LIMIT : AnchorRatioLimit principal

/-- A3: exact cofinal spectral pair premise. Under A2 it is equivalent
to TPC. Its use is strictly a conditional architecture test. -/
axiom A3_COFINAL_SPECTRAL_PAIRS :
  CofinalSpectralPairs principal (criticalAnchor principal)

theorem REGISTERED_CONDITIONAL_RECEIVER :
    ReceiverConclusions principal :=
  AHVRPNT_HVR_GP_GGH_CONDITIONAL_RECEIVER principal
    (ahvrpntUnconditional 1 principal DirichletCharacter.isPrimitive_one_level_one)
    A1_ORDERED_CUTOFF_LIMIT A2_FIXED_ANCHOR_RATIO_LIMIT
    A3_COFINAL_SPECTRAL_PAIRS

theorem AXIOMATIC_RECEIVER_TPC : TwinPrimeConjecture :=
  RECEIVER_CONCLUSIONS_TO_TPC principal REGISTERED_CONDITIONAL_RECEIVER

#print axioms AHVRPNT_HVR_GP_GGH_CONDITIONAL_RECEIVER
#print axioms REGISTERED_CONDITIONAL_RECEIVER
#print axioms AXIOMATIC_RECEIVER_TPC

end AttackOnTPC.AxiomaticReceiver.Admitted
