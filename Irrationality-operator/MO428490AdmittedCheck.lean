import OMAStatements.S_mo_428490
import CHEBYSHEV_LUCAS_LEHMER.MO428490_AdmittedClosure
import NativeImports.MO428490

/-!
A deliberately admitted integration check for MO-428490.
It verifies that the exact public statement, four named WX admissions,
and the native donor surface coexist in one package import graph.
It does not prove any WX endpoint.
-/

#check OMA.MO428490_AdmittedClosure.main
#check OMA.MO428490_AdmittedClosure.WX1_mersenne
#check OMA.MO428490_AdmittedClosure.WX2_wagstaff
#check OMA.MO428490_AdmittedClosure.WX3_base3_wagstaff
#check OMA.MO428490_AdmittedClosure.WX4_base3_repunit
#check LucasLehmer.order_ω
#check Pell.y_dvd_iff
#check Nat.fib_gcd
