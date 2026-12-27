import SCBGoal01.Spine.Obstruction

/-! Goal 01. The native physical projection of the frozen joint implication. -/

set_option autoImplicit false

namespace SCBGoal01
open MethbokeAddon.EhrenfestObstruction

theorem main : Statement := not_NSE_B

#check (SCBGoal01.main :
  (∃ ν : ℝ, StoppedCommutatorBound ν) →
    ¬ (∀ ν : ℝ, 0 < ν → NSE_B ν))
#print axioms SCBGoal01.main

end SCBGoal01
