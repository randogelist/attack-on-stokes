import MonsterTheoremStraightLine

/-!
# Work check for shared straight-line MONSTER_THEOREM optimality

This target forces elaboration of the register-program semantics, the global
degree invariant, the canonical reused-register trace program, the universal
multiplication-count lower bound, and the matching exact-count witness.

It contains no dummy instances and does not import the generic
`FactorExtrema.Monster` receiver.  A native pass remains work evidence only and
does not itself establish final certification, database admission, binary
publication, or A-Tier promotion.
-/

set_option autoImplicit false

#check @MonsterTheorem.StraightLine.Program
#check @MonsterTheorem.StraightLine.Program.polynomial
#check @MonsterTheorem.StraightLine.Program.output
#check @MonsterTheorem.StraightLine.Program.mulCount
#check @MonsterTheorem.StraightLine.Program.polynomial_degree_le
#check @MonsterTheorem.StraightLine.Program.output_degree_le
#check @MonsterTheorem.StraightLine.traceProgram
#check @MonsterTheorem.StraightLine.traceProgram_output
#check @MonsterTheorem.StraightLine.traceProgram_mulCount
#check @MonsterTheorem.StraightLine.Converter
#check @MonsterTheorem.StraightLine.converter_mulCount_lower
#check @MonsterTheorem.StraightLine.canonicalConverter
#check @MonsterTheorem.StraightLine.canonicalConverter_mulCount
#check @MonsterTheorem.StraightLine.MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY

#print axioms MonsterTheorem.StraightLine.Program.polynomial_degree_le
#print axioms MonsterTheorem.StraightLine.Program.output_degree_le
#print axioms MonsterTheorem.StraightLine.traceProgram_output
#print axioms MonsterTheorem.StraightLine.traceProgram_mulCount
#print axioms MonsterTheorem.StraightLine.converter_mulCount_lower
#print axioms MonsterTheorem.StraightLine.canonicalConverter_mulCount
#print axioms MonsterTheorem.StraightLine.MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY
