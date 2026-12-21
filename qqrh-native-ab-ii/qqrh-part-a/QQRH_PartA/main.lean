import CX_this
import RHMaster.QQRHClosure
import QQRH_PartB.Spine.Score

/-! Part A uses only the score definition from the Part B modules. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartA

section
variable {K : ℕ → ℕ}

theorem factor16_of_CX_this (h : CX_this K) : PrimeRootFactor16 K :=
  h.2

theorem rh_of_CX_this (h : CX_this K) : _root_.RiemannHypothesis :=
  h.1.2.2.mp (factor16_of_CX_this h)
end

theorem rh_of_cofinal : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mpr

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
