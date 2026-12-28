import QPPotential
import SequenceClosure
import ValuationConverse

/- This file reports actual dependency lists and the exact open interfaces.
   No research premise is installed as a global axiom. -/
#print CollatzAV.MazurNaturalDensityInput
#print CollatzAV.AveragedValuationControl
#print CollatzAV.ValuationSequenceControl
#print CollatzAV.CollatzConjecture

#check CollatzAV.FULL_CONDITIONAL_COLLATZ
#check CollatzAV.FULL_SEQUENCE_CONDITIONAL_COLLATZ
#check CollatzAV.VALUATION_CONTROL_IFF_COLLATZ
#check CollatzAV.SEQUENCE_BAD_MASS_TENDS_TO_ZERO

#print axioms CollatzAV.terminates_iff_ordinary
#print axioms CollatzAV.Q_VALUATION_IDENTITY
#print axioms CollatzAV.Q_CONTRACTION_ON_BAD
#print axioms CollatzAV.Q_LOG_IDENTITY
#print axioms CollatzAV.POINTWISE_VALUATION_BUDGET
#print axioms CollatzAV.VALUATION_COUNTING_BOUND
#print axioms CollatzAV.ABEL_IDENTITY
#print axioms CollatzAV.MAZUR_NATURAL_TO_LOG
#print axioms CollatzAV.SEQUENCE_BAD_MASS_TENDS_TO_ZERO
#print axioms CollatzAV.FULL_CONDITIONAL_COLLATZ
#print axioms CollatzAV.FULL_SEQUENCE_CONDITIONAL_COLLATZ
#print axioms CollatzAV.COLLATZ_IMPLIES_VALUATION_CONTROL
#print axioms CollatzAV.VALUATION_CONTROL_IFF_COLLATZ
