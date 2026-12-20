import QQRH_PartA.main
import QQRH_PartA.Spine.CapWedge
import QQRH_PartB.main

/-! Separate integration check against the published Part B theorem. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- Apply the exact nested implication to the published Part B theorem. -/
theorem after_partB : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  partA_score PartB.partB

/-- The project cap supplies cofinal slopes independently of the frozen equivalence. -/
theorem partAB : _root_.RiemannHypothesis :=
  after_partB cofinal_of_project_cap

end QQRHPrimeRootArithmetic.PartA

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartB.partB

example : _root_.RiemannHypothesis :=
  QQRHPrimeRootArithmetic.PartA.partAB

#check QQRHPrimeRootArithmetic.PartA.after_partB
#check QQRHPrimeRootArithmetic.PartA.partAB
#print axioms RHRed.Box.cap
#print axioms QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartA.allSlopes_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.after_partB
#print axioms QQRHPrimeRootArithmetic.PartA.partAB
