import OZTConditional.Spine.Definitions

/-!
# Odd zeta transcendence under three explicit hypotheses

S01 supplies PartA. Its unconditional proof would use only the ambient foundations.
S02 transfers PartA to PartB.
S03 deduces OZT from PartB.

This theorem composes the three inputs. All three are local hypotheses.
-/

set_option autoImplicit false

namespace OZT.AB

theorem conditional_ozt
    (hA : PartA)
    (hAB : PartA → PartB)
    (hBOZT : PartB → OZT) :
    OZT :=
  hBOZT (hAB hA)

end OZT.AB

#print OZT.AB.conditional_ozt
#print axioms OZT.AB.conditional_ozt
