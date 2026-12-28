import Ramanujanse.T3Liouville.Converse.main

/-! Interface checks. WX01 occurs as a proposition in the reductions.
No declaration of the open implication as a theorem is requested. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville.Converse

#check @normDrop_eq_payment
#check @one_test_all_times
#check @drop_iff_payment
#check @guard_iff
#check @stopped_iff_loss_payment
#check @not_cx_iff_fixed
#check @scb_iff_loss
#check @loss_to_fixed
#check @uniform_diss
#check @discounted_le
#check @certificate_prefix_lt
#check @STATIC_TEST_NOT_CX
#check @B_ZERO_NOT_CX
#check @A_HIGH_TO_LOW
#check @fast_record
#check @late_descent
#check @positiveTail_iff_missing
#check @positiveTail_iff_bandSlope
#check @positiveTail_iff_bounded_cost
#check @record_core
#check @scb_iff_omission
#check @UNIT_SCB_IFF_BAND
#check @UNIT_FAILURE_IFF_DESCENTS
#check @scb_of_record_cost
#check @WX01_IFF_EQUIVALENCE
#check @WX01_IFF_CLOCK_TRANSFER
#check @UNIT_WX01_IFF_RECORD_OMISSION
#check @UNIT_WX01_IFF_BAND
#check @WX01_IFF_LIFT_OF_ATTACHMENTS
#check @WX01_IFF_WEIGHT_OF_ATTACHMENTS

example (ν : ℝ) (hν : 0 < ν) :
    (¬ CX_LIOUVILLE ν → StoppedCommutatorBound ν) ↔
      (FixedDrop ν hν → LossDrop ν hν) :=
  WX01_IFF_CLOCK_TRANSFER hν

example (ν : ℝ) (hν : 0 < ν) (h : StoppedCommutatorBound ν) :
    ¬ CX_LIOUVILLE ν :=
  (not_cx_iff_fixed ν hν).mpr (loss_to_fixed ν hν ((scb_iff_loss ν hν).mp h))

example (ν : ℝ) (hν : 0 < ν) (h : A ν 1) : ¬ CX_LIOUVILLE ν :=
  B_ZERO_NOT_CX hν h

example (ν : ℝ) (hν : 0 < ν) (h : B ν (3 / 2)) : ¬ CX_LIOUVILLE ν :=
  STATIC_TEST_NOT_CX hν (c := 3 / 2) (p := 1) (by norm_num) zero_le_one h

example : (¬ CX_LIOUVILLE 1 → StoppedCommutatorBound 1) ↔
    (FiniteFront 1 → Omission) := UNIT_WX01_IFF_RECORD_OMISSION

example : (¬ CX_LIOUVILLE 1 → StoppedCommutatorBound 1) ↔
    (FiniteFront 1 → BandedFront) := UNIT_WX01_IFF_BAND

end T3Liouville.Converse
end
