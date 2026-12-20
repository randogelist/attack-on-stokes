import QQRH_PartA.Spine.Frozen
import QQRH_PartA.Spine.Cofinal
import QQRH_PartB.Spine.Score

/-! Part A. The only Part B module imported here defines the score. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- The requested nested implication. The cofinal premise suffices on its own. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  fun _ => rh_of_cofinal

/-- The same implication at the frozen §04 score. -/
theorem partA_score :
    CX_this PartB.score → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  partA PartB.score

/-- A separate logical consequence. This direction goes through the RH
    equivalence inside CX_this. It is not the §09 arithmetic argument. -/
theorem cofinal_of_CX_this {K : ℕ → ℕ} (h : CX_this K) :
    RHMaster.CofinalSlopeQQRH :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mp (rh_of_CX_this h)

end QQRHPrimeRootArithmetic.PartA

example : ∀ K : ℕ → ℕ, QQRHPrimeRootArithmetic.CX_this K →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA_score

#check QQRHPrimeRootArithmetic.PartA.partA
#check QQRHPrimeRootArithmetic.PartA.partA_score
#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms RHMaster.rh_iff_cofinalSlopeQQRH
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_cofinal
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.partA
#print axioms QQRHPrimeRootArithmetic.PartA.partA_score
