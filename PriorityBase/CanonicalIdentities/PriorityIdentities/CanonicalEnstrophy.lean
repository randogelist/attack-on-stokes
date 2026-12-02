import MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound

open Set Filter SingularClosure
open MethbokeAddon.WeakFouriermanB
open scoped BigOperators Topology

namespace MethbokeAddon.EhrenfestObstruction

example
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      canonicalEnstrophy ν hν a n t ≤ C :=
  initial_front_eventual_canonical_enstrophy_bound ν hν a S T u p H hTS

end MethbokeAddon.EhrenfestObstruction

#print axioms MethbokeAddon.EhrenfestObstruction.initial_front_eventual_canonical_enstrophy_bound
