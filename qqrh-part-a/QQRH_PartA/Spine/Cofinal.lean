import RHMaster.QQRHClosure

/-! Only the project definition of cofinal real slopes is used here. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

theorem rh_of_cofinal : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mpr

end QQRHPrimeRootArithmetic.PartA
