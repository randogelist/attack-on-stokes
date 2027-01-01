import CollatzPosDens.Case3.C3H17CapUp
import CollatzPosDens.Case3.C3H17ValuesDataBase
import CollatzPosDens.Case3.C3H17Lip
import CollatzPosDens.CharSum.ChBlockWeight
import CollatzPosDens.CharSum.ChExpCubic
import CollatzPosDens.Renewal.RnRawMass
import CollatzPosDens.Renewal.RnPascalTotal
import CollatzPosDens.StoppingTrace.TrCapFactor
import CollatzPosDens.Case3.C3PascalSecondTail

/-!
Independent Lean 4.33 check of the nine failing Foundation imports from r2.
Each declaration below belongs to the upstream proof. This module imports
neither IntervalSolution nor the unconditional density endpoint.
-/
set_option autoImplicit false

#print axioms CollatzPosDens.c3H17CapUp_of_mem
#print axioms CollatzPosDens.C3H17Values.lane_add_mul
#print axioms CollatzPosDens.c3H17Lip_of_lt
#print axioms CollatzPosDens.two_mul_length_le_sum_of_chBlockWeight_ne_zero
#print axioms CollatzPosDens.cubic_le_exp_neg
#print axioms CollatzPosDens.mem_rawWords
#print axioms CollatzPosDens.hasSum_varpiIn
#print axioms CollatzPosDens.trCapFactor_of_mem
#print axioms CollatzPosDens.hasSum_mul_varpi_indicator_Ioi
