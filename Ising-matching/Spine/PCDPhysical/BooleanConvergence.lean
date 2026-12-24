import Spine.PCDPhysical.AnalyticConvergence
import Spine.PCDPhysical.BooleanInvariant

/-! Final convergence into the common Boolean-model critical invariant.
This consumes the actual local Set/Bool law adapter and keeps the optional
literal external OpenAI import out of this package. -/
namespace IsingMatching.PC31Physical
open Filter Topology
open IsingMatching.PC31Invariant

theorem PC31_ORDERED_TENDSTO_BOOLEAN_INVARIANT :
    Tendsto pc31VolumeLimit atTop (𝓝 (critical booleanInvariant)) := by
  rw [← PC31_BOOLEAN_CRITICAL_EQ]
  exact PC31_ORDERED_TENDSTO_PHYSICAL

theorem PC31_ANALYTIC_TENDSTO_BOOLEAN_INVARIANT :
    Tendsto pc31AnalyticRoot atTop (𝓝 (critical booleanInvariant)) := by
  rw [← PC31_BOOLEAN_CRITICAL_EQ]
  exact PC31_ADAPTIVE_ANALYTIC_TENDSTO

end IsingMatching.PC31Physical
