import FRONTIER_WITNESS.Spine.Moving
import FRONTIER_WITNESS.Spine.SupplySW
import FRONTIER_WITNESS.Spine.SupplyPairs

/-! The two analytic estimates are explicit parameters. The numerical
instance in FRONTIER_WITNESS.Finite is independent of these inputs. -/
namespace FrontierWitness

theorem FRONTIER_WITNESS_MOVING (sw : UniformThetaSaving) (sv : TwoFormSieve) :
    MovingFrame :=
  moving_of_cells (cellSupply_of_theta sw (cellPairSieve_of_twoFormSieve sv))

end FrontierWitness
