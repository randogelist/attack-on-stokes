import QFASafeH1Restart.ConditionalTail

open MeasureTheory Set Filter
open scoped BigOperators Interval Topology

namespace MethbokeAddon.QuasiFeffermanA

open QFA.Representation QFA.Endpoints.Restart

example
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν a u G) (hS : 0 < S) (hν : 0 < ν) (ha : a ≠ 0) :
    Nonempty (SafeH1Restart S ν a u G) :=
  LerayHopf.exists_safe_h1_restart h hS hν ha

end MethbokeAddon.QuasiFeffermanA

#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart
