import CollatzDeltaOne.GoodPaths.Tail
import CollatzDeltaOne.GoodPaths.Steer

/-! Strict positivity for the ordinary, unbounded hitting-time count.
This target leaves the separate r7 numerical constant unchanged. -/
namespace CollatzDeltaOne.GoodPaths

theorem main : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  positive_of_cell common_cell

#print axioms CollatzDeltaOne.GoodPaths.main

end CollatzDeltaOne.GoodPaths
