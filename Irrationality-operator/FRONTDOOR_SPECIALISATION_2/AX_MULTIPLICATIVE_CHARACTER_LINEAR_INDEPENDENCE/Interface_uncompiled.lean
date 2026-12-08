import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Artin's linear independence of distinct unital multiplicative
functions, including functions that may take the value zero. -/
def AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE : Prop :=
  ∀ (M I F : Type) [Monoid M] [Field F] (f : I → M → F),
    (∀ i, f i 1 = 1) →
    (∀ i x y, f i (x * y) = f i x * f i y) →
    Function.Injective f →
    LinearIndependent F f

end NumberTheory.FrontdoorSpecialisation2
