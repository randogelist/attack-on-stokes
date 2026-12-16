import SOLOBOLORH.Spine.S05_ArithmeticRank

namespace SOLOBOLORH
open BKQRH_OZDI.FourierCertificate
def KernelStable : Prop :=
  ∀ P : Probe, value P = 0 → ∀ i : ℕ × ℕ, value (MvPolynomial.pderiv i P) = 0
-- BX: derive KernelStable from CX_01 using S03–S05.
-- Handle P=0 and i outside P.vars separately.
end SOLOBOLORH
