import MethbokeAddon.EhrenfestObstruction.Root

open MethbokeAddon.EhrenfestObstruction

#check (MethbokeAddon.EhrenfestObstruction.EHRENFEST_OBSTRUCTION :
  ∀ (ν : ℝ), 0 < ν → StoppedCommutatorBound ν → ¬ NSE_B ν)

#print axioms MethbokeAddon.EhrenfestObstruction.EHRENFEST_OBSTRUCTION
