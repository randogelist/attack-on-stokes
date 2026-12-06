import Zeta3Anchor.Certified

/-!
Preserved original Apéry–Beukers endpoint.
This module introduces no AHVR input or new axiom.
-/

namespace Zeta3Original

theorem ORIGINAL_ZETA3_IRRATIONAL :
    Irrational Zeta3Anchor.zetaThree :=
  Zeta3Anchor.ZETA3_IRRATIONAL

theorem ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL :
    ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta 3 :=
  Zeta3Anchor.ZETA3_RIEMANN_NO_RATIONAL

end Zeta3Original
