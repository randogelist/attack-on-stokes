import BKQRH_OZDI.Accelerated.Spine.Kernel
namespace BKQRH_OZDI.Accelerated
noncomputable def rate (a r : ℕ) : ℝ :=
  2*(r : ℝ) - ((a : ℝ)-2*r)*Real.log r +
    r*Real.log (2+1/(r : ℝ))
-- Pending: factorial bound, integral comparison, Stirling and PNT
-- adapter; prove rate 15 2 < 0 using certified logarithm bounds.
end BKQRH_OZDI.Accelerated
