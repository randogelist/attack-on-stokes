import CollatzDeltaOne.Positive.Cubic.Spine.Smooth

/-!
The endpoint is strict positivity for the ordinary map. This proof
does not specify the rank at which the tail becomes smaller than 1/4.
It does not assert the separate numerical bound in CollatzDeltaOne.main.
-/
namespace CollatzDeltaOne.Positive

theorem main : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  Cubic.positive_of_smoothing Cubic.smoothing

#print axioms CollatzDeltaOne.Positive.main

end CollatzDeltaOne.Positive
