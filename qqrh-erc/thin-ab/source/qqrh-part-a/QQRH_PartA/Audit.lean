import QQRH_PartA.Combined

/-! Original QQRH corollaries and reports outside the partAB import graph. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

variable {K : ℕ → ℕ}

theorem factor16_of_CX_this (h : CX_this K) : PrimeRootFactor16 K :=
  h.2

theorem rh_of_CX_this (h : CX_this K) : _root_.RiemannHypothesis :=
  h.1.2.2.mp (factor16_of_CX_this h)

end QQRHPrimeRootArithmetic.PartA

namespace QQRHPrimeRootArithmetic.PartB

/-- The two intermediate conclusions can be audited without the reflection step. -/
theorem partB_score_tail : ∃ m₀ : ℕ, ∀ m ≥ m₀, score m = 0 :=
  score_eventually_zero termRounding (eventualRaw_of_budget gaussianBudget_proof)

theorem partB_factor16 : PrimeRootFactor16 score :=
  factor16_of_eventual termRounding (eventualRaw_of_budget gaussianBudget_proof)

end QQRHPrimeRootArithmetic.PartB

namespace QQRHPrimeRootArithmetic.PartA

/-- A separate logical consequence. This direction goes through the RH
    equivalence inside CX_this. It is not the §09 arithmetic argument. -/
theorem cofinal_of_CX_this {K : ℕ → ℕ} (h : CX_this K) :
    RHMaster.CofinalSlopeQQRH :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mp (rh_of_CX_this h)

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

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartA.unified.2.1

example : RHMaster.CofinalSlopeQQRH :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.1

example : _root_.RiemannHypothesis :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.2

#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this

#print axioms QQRHPrimeRootArithmetic.PartB.partB_score_tail
#print axioms QQRHPrimeRootArithmetic.PartB.partB_factor16

#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#check QQRHPrimeRootArithmetic.PartA.unified
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartB.partB_score_tail
#print axioms QQRHPrimeRootArithmetic.PartB.partB_factor16
#print axioms QQRHPrimeRootArithmetic.PartA.unified
