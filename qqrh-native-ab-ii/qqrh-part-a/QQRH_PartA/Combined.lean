import QQRH_PartA.main
import QQRH_PartA.Spine.CapWedge
import QQRH_PartB.main

/-! Unified check of the frozen Part A and Part B endpoints. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- Apply the exact nested implication to the published Part B theorem. -/
theorem after_partB : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  partA_score PartB.partB

/-- The project cap supplies cofinal slopes independently of the frozen equivalence. -/
theorem partAB : _root_.RiemannHypothesis :=
  after_partB cofinal_of_project_cap

/-- One result records the generic implication, the fixed-score witness,
    the independent cofinal premise and the resulting RH conclusion. -/
theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, PartB.partB, cofinal_of_project_cap, partAB⟩

end QQRHPrimeRootArithmetic.PartA

example : ∀ K : ℕ → ℕ, QQRHPrimeRootArithmetic.CX_this K →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.unified.1

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA_score

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartA.unified.2.1

example : RHMaster.CofinalSlopeQQRH :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.1

example : _root_.RiemannHypothesis :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.2

-- Report directly from this module even when Lake restores every import.
#check QQRHPrimeRootArithmetic.PartA.partA
#check QQRHPrimeRootArithmetic.PartA.partA_score
#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#check QQRHPrimeRootArithmetic.PartB.partB
#check QQRHPrimeRootArithmetic.PartA.after_partB
#check QQRHPrimeRootArithmetic.PartA.partAB
#check QQRHPrimeRootArithmetic.PartA.unified

#print axioms RHMaster.rh_iff_cofinalSlopeQQRH
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_cofinal
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.partA
#print axioms QQRHPrimeRootArithmetic.PartA.partA_score
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.jump14Infinite
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.gaussianBudget_proof
#print axioms RHRed.Box.cap
#print axioms QQRHPrimeRootArithmetic.PartB.lowHeightExclusion
#print axioms QQRHPrimeRootArithmetic.PartB.source_envelope
#print axioms QQRHPrimeRootArithmetic.PartB.wave_uniform
#print axioms QQRHPrimeRootArithmetic.PartB.partB_score_tail
#print axioms QQRHPrimeRootArithmetic.PartB.partB_factor16
#print axioms QQRHPrimeRootArithmetic.PartB.reflectCap
#print axioms QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartA.allSlopes_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.after_partB
#print axioms QQRHPrimeRootArithmetic.PartA.partAB
#print axioms QQRHPrimeRootArithmetic.PartA.unified
