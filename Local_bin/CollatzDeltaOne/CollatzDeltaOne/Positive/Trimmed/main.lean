import CollatzDeltaOne.Positive.Spine.Rate

/-!
Strict positivity for the ordinary density of the basin of 1.
Keep a good inverse prefix and a free block. A fourth-order discrepancy
bound controls the change of the free block, and a geometric tail pays
for the next barrier test. The uniform summable loss lets us choose the
initial residue once, before passing to the ordinary density limit.
This argument gives no prescribed numerical lower bound.
-/
namespace CollatzDeltaOne.Positive.Trimmed

theorem main : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  close rate

#print axioms rate
#print axioms close
#print axioms main

end CollatzDeltaOne.Positive.Trimmed
