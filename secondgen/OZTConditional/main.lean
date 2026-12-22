import OZTConditional.Spine.Definitions

/-!
# Odd zeta transcendence under three explicit hypotheses

Reserve the marker !=! for each stage once independently verified.
S01  Standard axioms → PartA. Its Lean goal is a closed proof of PartA.
S02  PartA → PartB.
S03  PartB → OZT.

This theorem composes the three inputs. All three are local hypotheses.
-/

set_option autoImplicit false

namespace OZT.AB

abbrev Stage01 : Prop := PartA
abbrev Stage02 : Prop := PartA → PartB
abbrev Stage03 : Prop := PartB → _root_.OZT

theorem conditional_ozt
    (hA : PartA)
    (hAB : PartA → PartB)
    (hBOZT : PartB → OZT) :
    OZT :=
  hBOZT (hAB hA)

/-- The same conditional implication with all three stages bundled. -/
theorem ozt_of_stages (h : Stage01 ∧ Stage02 ∧ Stage03) : _root_.OZT :=
  conditional_ozt h.1 h.2.1 h.2.2

end OZT.AB

#print OZT.AB.conditional_ozt
#print axioms OZT.AB.conditional_ozt
#print OZT.AB.ozt_of_stages
#print axioms OZT.AB.ozt_of_stages
