import RHRedPrimeRoot.Spine.Radial

/-! The uniform root window supplies the auxiliary primes for the data
construction. The compact height estimate still supplies the arithmetic bound. -/

namespace RHRedPrimeRoot

theorem radialRH : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound

end RHRedPrimeRoot
