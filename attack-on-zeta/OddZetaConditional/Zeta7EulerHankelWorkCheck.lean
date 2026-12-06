import OddZetaConditional.Zeta7EulerHankelAxioms

/-!
# Native work-check target for the conditional Euler--Hankel spine

Run only on an explicitly assigned native E: worker. This source file is
not a record of execution. The parameterized core should have no custom
research axioms; the optional closed wrapper deliberately depends on
AX01, AX02, AX03 and AX04. Retain the actual printed result rather than
assuming the dependency list before compilation.
-/

#check AttackOnZeta.PositiveRationalApproximation.rational_positive_gap_floor
#check AttackOnZeta.PositiveRationalApproximation.irrational_of_integer_envelope_budget
#check AttackOnZeta.Zeta7EulerHankel.eulerError_scaled_bound
#check AttackOnZeta.Zeta7EulerHankel.chebyshevInteger_recurrence
#check AttackOnZeta.Zeta7EulerHankel.hankelRoot_is_root
#check AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION
#check AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_FINITE_DENOMINATOR_EXCLUSION
#check AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_CONDITIONAL_IRRATIONALITY
#check AttackOnZeta.Zeta7EulerHankel.Research.ZETA7_EULER_HANKEL_CONDITIONAL_FORMAL_CLOSURE

#print axioms AttackOnZeta.PositiveRationalApproximation.irrational_of_integer_envelope_budget
#print axioms AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_CONDITIONAL_IRRATIONALITY
#print axioms AttackOnZeta.Zeta7EulerHankel.Research.ZETA7_EULER_HANKEL_CONDITIONAL_FORMAL_CLOSURE
