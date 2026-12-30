import CollatzDeltaOne.FixedNaturalDensity.Spine.Witness

namespace CollatzDeltaOne.FixedNaturalDensity
set_option autoImplicit false

/-- Existence and uniqueness are unconditional. The second conjunct
identifies exactly the extra arithmetic condition for strict positivity. -/
theorem main :
    (∃! δ : ℝ, LimitAt δ) ∧
    (CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ LayerFloor) :=
  ⟨unique_limit, positive_iff_layer⟩

#print axioms CollatzDeltaOne.histogram
#print axioms CollatzDeltaOne.prefix_limit
#print axioms unique_limit
#print axioms positive_iff_layer
#print axioms positive_iff_witnessed
#print axioms layer_iff_witnessed
#print axioms positive_of_weight_nonvanishing
#print axioms main

end CollatzDeltaOne.FixedNaturalDensity
