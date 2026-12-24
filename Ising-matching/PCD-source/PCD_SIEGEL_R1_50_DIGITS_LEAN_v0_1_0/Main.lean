import IntegerCertificate

/- The default `lake build` checks the real proofs through the PCDSiegelR1
library. This small display program imports only the core arithmetic module,
so building its executable does not compile all of Mathlib to native code. -/

def main : IO Unit := do
  IO.println "FINITE_R1_ENDPOINT_50_DECIMAL_CERTIFICATE"
  IO.println "d=3; q=2; R=1; W_1(r_1)=1/2"
  IO.println "r_1 rounded to 50 decimal places:"
  IO.println "0.16731682234439568039121363749116424333793795210633"
  IO.println "The rounding and finite six-bond identity are theorems in this package."
  IO.println "This is not p_c(3,2). The infinite-volume error bound is not supplied."
