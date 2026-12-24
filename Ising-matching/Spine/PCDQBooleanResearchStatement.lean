import Spine.PCDQResearchStatement
import Spine.PCDPhysical.BooleanConvergence

/-! Cubic restriction of the general analytical family into the common
Boolean critical-cut invariant. The external OpenAI namespace is not
imported here; exact source compatibility is its own adapter check. -/
namespace IsingMatching
open Set Filter Topology
open PC31Physical PC31Invariant

theorem PCDQ_CUBIC_BOOLEAN_MATCH (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) :
    OrderedSolution W 3 1 = critical booleanInvariant :=
  (PCDQ_CUBIC_ORDERED_EQ W h31).trans PC31_BOOLEAN_CRITICAL_EQ

theorem PCDQ_CUBIC_BOOLEAN_TENDSTO (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) :
    Tendsto (volumeRoot W 3 1) atTop (𝓝 (critical booleanInvariant)) := by
  rw [← PC31_BOOLEAN_CRITICAL_EQ]
  exact PCDQ_CUBIC_VOLUME_TENDSTO W h31

/-- Generic broad convergence plus literal equality to the local
OpenAI-model-shaped Boolean cut, once that adapter is native verified. -/
theorem PCDQ_BOOLEAN_RESEARCH_STATEMENT {theta W} (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (h31 : CubicSliceCompatible W) :
    (∀ d q, Admissible d q →
      (∀ j, Tendsto (fun n => orderedRoot W d q n j)
        atTop (𝓝 (volumeRoot W d q j))) ∧
      Tendsto (volumeRoot W d q) atTop (𝓝 (p_c theta d q))) ∧
    OrderedSolution W 3 1 = critical booleanInvariant ∧
    Tendsto (volumeRoot W 3 1) atTop (𝓝 (critical booleanInvariant)) ∧
    Tendsto pc31AnalyticRoot atTop (𝓝 (critical booleanInvariant)) :=
  ⟨PC_DQ_ORDERED_CONVERGENCE B hV, PCDQ_CUBIC_BOOLEAN_MATCH W h31,
    PCDQ_CUBIC_BOOLEAN_TENDSTO W h31, PC31_ANALYTIC_TENDSTO_BOOLEAN_INVARIANT⟩

end IsingMatching
