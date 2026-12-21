import Lib.Weil.DualPair.Lift
import Lib.Weil.DualPair.PairReal

-- Module overview moved to GRH/Guide/Lib.Weil.md under Lib.Weil.DualPair.DescentsVanishDef.

/-- All descents g ↦ ∫θ(ω_{a,1}(g,h)f)Y(h)dh of Y from U(V) to U(W) vanish, for data f that are
the vacuum at the places of S ∪ S̄. -/
def DescentsVanish {E n m} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t} (W :
  Space E n s) (V : Space E m t) a S Y := ∀ f, Space.projOn _ S f = f →
  Space.lift (pairThetaKer W V a 1).swap f Y = 0
