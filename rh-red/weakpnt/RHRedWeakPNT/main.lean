import RHRedWeakPNT.Spine.Radial

/-! Separate direct-orbit endpoint. The uniform weak PNT constructs auxiliary
data. The arithmetic estimate still comes from the compact height argument. -/

namespace RHRedWeakPNT

theorem radialRH : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound RHRedWeakPNT.fixedBound

end RHRedWeakPNT
