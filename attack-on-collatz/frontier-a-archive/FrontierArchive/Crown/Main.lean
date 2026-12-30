import FrontierArchive.Crown.Deployment
import FrontierArchive.Crown.Closure

open CollatzHalfHeight

/-!
Deployment audit. The actual CROWN packet arithmetic is proved directly.
Root cardinality, counting Frontier A, the scalar budget, and the final
positive-lower-density input remain visible theorem hypotheses.
-/

#check CROWN_PACKET_CLOCK
#check CROWN_PACKET_REAL_AFFINE
#check CROWN_PACKET_TARGET_SET_BOUND
#check minimum_firstHit
#check FIRST_HIT_INVERSE_WEIGHT_BOUND
#check FIRST_HIT_WEIGHTED_ROOT_COUNT
#check ROOT_HALF_HARMONIC_FROM_SHELL_COUNTS
#check SHORT_BLOCK_GEOMETRIC_BOUND
#check CANONICAL_SHORT_LONG_GEOMETRIC_GAP
#check CANONICAL_FIXED_DEPTH_DECAY
#check CANONICAL_FRONTIER_A_IFF_MOVING_TAIL
#check FRONTIER_A_CROWN_SUPERDYADIC_DEPLOYED
#check FRONTIER_A_CROWN_SUPERDYADIC_COLLATZ_CONDITIONAL

#print FrontierAInterchange
#print CountingFrontierA
#print LowerNull
#print RootShellPowerBound
#print MazurLowerDensityInput

#print axioms HALF_HEIGHT_CONTRACTION
#print axioms HALF_HEIGHT_GREEN_BOUND
#print axioms ROUTED_TARGET_SET_BOUND
#print axioms CROWN_PACKET_CLOCK
#print axioms CROWN_PACKET_REAL_AFFINE
#print axioms CROWN_PACKET_TARGET_SET_BOUND
#print axioms POSITIVE_RECIPROCAL_PRODUCT_BOUND
#print axioms FINITE_CORRECTION_BOUND
#print axioms CLOCK_PRODUCT_IDENTITY
#print axioms firstHit_prefix_injective
#print axioms FIRST_HIT_INVERSE_WEIGHT_BOUND
#print axioms minimum_firstHit
#print axioms roots_empty_iff_collatz
#print axioms FIRST_HIT_WEIGHTED_ROOT_COUNT
#print axioms ODD_STEP_PARTITION
#print axioms ROOT_HALF_HARMONIC_FROM_SHELL_COUNTS
#print axioms budget_domination
#print axioms budget_tendsto_zero
#print axioms SHORT_BLOCK_GEOMETRIC_BOUND
#print axioms BLOCK_ODD_TAIL_GEOMETRIC_GAP
#print axioms Superdyadic.superdyadic_anchor
#print axioms FRONTIER_A_ZERO_CONDITIONAL
#print axioms FIXED_DEPTH_DECAY_DOES_NOT_SUPPLY_FRONTIER_A
#print axioms SUPERDYADIC_BLOCK_TO_NATURAL_LOWER_NULL
#print axioms SHALLOW_DENSITY_FINITE_EXHAUSTION
#print axioms BAD_DENSITY_IS_SUPERDYADIC_COUNTING
#print axioms CANONICAL_FIXED_DEPTH_DECAY
#print axioms CANONICAL_SHORT_LONG_GEOMETRIC_GAP
#print axioms CANONICAL_FRONTIER_A_IFF_MOVING_TAIL
#print axioms FRONTIER_A_CROWN_SUPERDYADIC_DEPLOYED
#print axioms FRONTIER_A_CROWN_SUPERDYADIC_COLLATZ_CONDITIONAL
