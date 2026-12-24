import Spine.PCDQOrderedConvergence
import Spine.PCDPhysical.AnalyticConvergence

/-! General research receiver and its explicit cubic specialization.
The general finite family must restrict to the independently constructed
cubic bond boxes. No universal FK backend is supplied by this module. -/
namespace IsingMatching
open Set Filter Topology
open PC31Physical

def CubicSliceCompatible (W : FiniteObservable) : Prop :=
  ∀ n p, W 3 1 n p = pcdBondBoxes n p

theorem PCDQ_CUBIC_ROOT_EQ (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) (n j : ℕ) :
    orderedRoot W 3 1 n j = pcdBoxRoot pcdBondBoxes n j := by
  unfold pcdBoxRoot orderedRoot
  congr 1
  apply Set.ext
  intro p
  change (p ∈ Icc 0 1 ∧ orderedLevel j ≤ W 3 1 n p) ↔
    (p ∈ Icc 0 1 ∧ orderedLevel j ≤ pcdBondBoxes n p)
  rw [h31 n p]

theorem PCDQ_CUBIC_VOLUME_EQ (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) (j : ℕ) :
    volumeRoot W 3 1 j = pc31VolumeLimit j := by
  unfold volumeRoot pc31VolumeLimit
  simp_rw [PCDQ_CUBIC_ROOT_EQ W h31]

theorem PCDQ_CUBIC_ORDERED_EQ (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) :
    OrderedSolution W 3 1 = physicalPC31 := by
  have he : OrderedSolution W 3 1 = pcdOrderedValue pcdBondBoxes := by
    change (⨅ j : ℕ, ⨆ n : ℕ, orderedRoot W 3 1 n j) =
      (⨅ j : ℕ, ⨆ n : ℕ, pcdBoxRoot pcdBondBoxes n j)
    simp_rw [PCDQ_CUBIC_ROOT_EQ W h31]
  exact he.trans PC31_ORDERED_PHYSICAL

theorem PCDQ_CUBIC_THRESHOLD_EQ {theta W} (B : OrderedBackend theta W)
    (h31 : CubicSliceCompatible W) : p_c theta 3 1 = physicalPC31 :=
  (ORDERED_ROOT_IDENTIFICATION B 3 1 (by norm_num [Admissible])).symm.trans
    (PCDQ_CUBIC_ORDERED_EQ W h31)

theorem PCDQ_CUBIC_VOLUME_TENDSTO (W : FiniteObservable)
    (h31 : CubicSliceCompatible W) :
    Tendsto (volumeRoot W 3 1) atTop (𝓝 physicalPC31) := by
  have he : volumeRoot W 3 1 = pc31VolumeLimit := funext (PCDQ_CUBIC_VOLUME_EQ W h31)
  rw [he]
  exact PC31_ORDERED_TENDSTO_PHYSICAL

/-- Broad statement under the actual general backend contract, together
with the independently proved cubic analytical reference slice. -/
theorem PCDQ_RESEARCH_STATEMENT {theta W} (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (h31 : CubicSliceCompatible W) :
    (∀ d q, Admissible d q →
      (∀ j, Tendsto (fun n => orderedRoot W d q n j)
        atTop (𝓝 (volumeRoot W d q j))) ∧
      Tendsto (volumeRoot W d q) atTop (𝓝 (p_c theta d q))) ∧
    OrderedSolution W 3 1 = physicalPC31 ∧
    p_c theta 3 1 = physicalPC31 ∧
    Tendsto (volumeRoot W 3 1) atTop (𝓝 physicalPC31) ∧
    Tendsto pc31AnalyticRoot atTop (𝓝 physicalPC31) :=
  ⟨PC_DQ_ORDERED_CONVERGENCE B hV, PCDQ_CUBIC_ORDERED_EQ W h31,
    PCDQ_CUBIC_THRESHOLD_EQ B h31, PCDQ_CUBIC_VOLUME_TENDSTO W h31,
    PC31_ADAPTIVE_ANALYTIC_TENDSTO⟩

end IsingMatching
