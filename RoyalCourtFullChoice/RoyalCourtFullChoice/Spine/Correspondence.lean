import RoyalCourtFullChoice.Spine.Classification
import RoyalCourtFullChoice.Spine.Ordering

/-! Recover each exact coloring and each strict well-order by composing the two explicit maps. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

def signFromOrder (r : X → X → Prop) : Coloring X :=
  fun P N => Separated P N ∧ earlierPositive r P N

theorem signFromOrder_exact {r : X → X → Prop} (h : StrictOrderWithMinima r) :
    ExactColoring (signFromOrder r) :=
  normalize_red (first_coloring h.2.2.2)

theorem signFromOrder_edge {red : Coloring X} (h : ExactColoring red) :
    signFromOrder (edge red) = red := by
  funext P N
  exact propext (exact_red_iff h P N).symm

theorem edge_signFromOrder {r : X → X → Prop} (h : StrictOrderWithMinima r) :
    edge (signFromOrder r) = r := by
  funext x y
  apply propext
  change (Separated (singletonPart x) (singletonPart y) ∧
    earlierPositive r (singletonPart x) (singletonPart y)) ↔ r x y
  constructor
  · intro a
    obtain ⟨z, hz, hzlt⟩ := a.2
    change z = x at hz
    subst z
    exact hzlt y rfl
  · intro hxy
    constructor
    · intro t htx hty
      change t = x at htx
      change t = y at hty
      have exy : x = y := htx.symm.trans hty
      exact h.1 x (Eq.mpr (congrArg (r x) exy) hxy)
    · refine ⟨x, rfl, ?_⟩
      intro t ht
      change t = y at ht
      subst t
      exact hxy

end RoyalCourt.FullChoice
