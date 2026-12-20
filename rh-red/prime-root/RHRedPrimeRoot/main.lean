import RHRedPrimeRoot.Prepared

/-! Finish proof packing from the checked replacements in Prepared. -/

namespace RHRedPrimeRoot

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  PrimeRootPacking.finish ``RHRedPrimeRoot.directRH `RHRedPrimeRoot.radialRH
    ``RHRedPrimeRoot.prime_window (scope := .proofs)

example : _root_.RiemannHypothesis := RHRedPrimeRoot.radialRH
#print axioms RHRedPrimeRoot.radialRH

end RHRedPrimeRoot
