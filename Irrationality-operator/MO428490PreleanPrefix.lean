import OMAStatements.S_mo_428490
import NativeImports.MO428490
import CHEBYSHEV_LUCAS_LEHMER.MO428490_CX
import CHEBYSHEV_LUCAS_LEHMER.MO428490_AdmittedClosure
import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_Arithmetic

/-!
MO-428490 verified prelean prefix.
This target contains only modules observed to build successfully in the
authorized Leaner-05 runs: the public statement, native donor surface,
explicitly admitted public endpoint, and arithmetic layer.
It intentionally excludes the currently failing Fibonacci, Pell,
quadratic-unit, quadratic-formula, Legendre, Layer1 and allocation
candidate modules.
-/

#check OMA.S_mo_428490.main
#check OMA.MO428490_AdmittedClosure.main
#check OMA.MO428490_Prelean_Arithmetic.N_neg_two_eq
#check OMA.MO428490_Prelean_Arithmetic.N_pos_two_eq
#check OMA.MO428490_Prelean_Arithmetic.N_pos_three_eq
#check OMA.MO428490_Prelean_Arithmetic.N_neg_three_eq
#check LucasLehmer.order_ω
#check Pell.y_dvd_iff
#check Nat.fib_gcd
