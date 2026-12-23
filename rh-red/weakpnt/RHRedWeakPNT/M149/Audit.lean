import RHRed.GIGAGP.M149Proof.Machine
import KTheta6N.Spine.PNTA_Consequences
import ProductTransfer
import Statements

/-! Audit the arithmetic and analytic dependencies used by the M149 reductions. -/

#print axioms GPArithmetic.M149.Machine.unique_halt
#print axioms GPArithmetic.M149.Machine.haltsOnBlank_iff_firstPair
#print axioms chebyshev_asymptotic_pnt
#print axioms NativeGRHAmend.nativeGRH_of_cofinalProductLower
