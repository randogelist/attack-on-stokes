import CX_this

/-! Projections from the original frozen endpoint for any score. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

variable {K : ℕ → ℕ}

theorem factor16_of_CX_this (h : CX_this K) : PrimeRootFactor16 K :=
  h.2

theorem rh_of_CX_this (h : CX_this K) : _root_.RiemannHypothesis :=
  h.1.2.2.mp (factor16_of_CX_this h)

end QQRHPrimeRootArithmetic.PartA
