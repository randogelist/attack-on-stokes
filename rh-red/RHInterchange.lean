import RHCriterion
import RHNative.CompactPrimeError

namespace RHInterchange

theorem fixedBound : FixedPrimeBound := by
  intro d hd ε hε
  let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd⟩
  exact RHNative.CompactPrimeError.eventually_primeError_le_rpow P hε

theorem directRH : _root_.RiemannHypothesis := fromFixedBound fixedBound

#print axioms directRH
end RHInterchange
