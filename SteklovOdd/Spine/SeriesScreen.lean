import Spine.OddTailOrder
import Spine.PairBound
import Spine.TailThreshold
import Spine.ParitySplit

/-! Explicit nonnegative thresholds for two-mode series and decreasing
series supported on odd frequencies. -/

namespace SteklovOdd

theorem pairSeries_excess (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht' : t ≤ 1 / 2) (hab : 4 * |v 1| ≤ |v 0|) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v 2) t d q ≤ oddCosRecip t * halfCost v 2 := by
  have hw : halfSeries v 2 = pairWave (v 0) (v 1) := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [pairWave]
  have hc : halfCost v 2 = Real.pi / 2 * ((v 0) ^ 2 + 2 * (v 1) ^ 2) := by
    rw [halfCost, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num
  refine ⟨pairShift (v 1) t, pairLevel (v 0) t, by unfold pairLevel; exact sq_nonneg _, ?_⟩
  rw [hw, hc]
  exact pairWave_bound ht ht' hab

def OrderedOdd (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ i, evenPart v N i = 0) ∧
    AntitoneOn (oddWave (oddPart v N) N) (Set.Icc (0 : ℝ) Real.pi)

theorem orderedOdd_of_coeff (v : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (he : ∀ i, evenPart v N i = 0)
    (hv : (∑ i ∈ Finset.range N, if i = 0 then 0 else
      ((2 * i + 1 : ℕ) : ℝ) ^ 2 * |oddPart v N i|) ≤ oddPart v N 0) :
    OrderedOdd v N :=
  ⟨he, oddWave_antitone (oddPart v N) hN hv⟩

theorem orderedOdd_excess (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ho : OrderedOdd v N) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  have he (x : ℝ) : halfSeries (evenPart v N) N x = 0 := by simp [halfSeries, ho.1]
  have hw : halfSeries v N = oddWave (oddPart v N) N := by
    funext x
    rw [halfSeries_split, he, add_zero]
  have hc : halfCost v N = oddCost (oddPart v N) N := by
    rw [halfCost_split]
    simp [halfCost, ho.1]
  have hf := continuous_oddWave (oddPart v N) N
  have hbal : oddWave (oddPart v N) N (Real.pi * t / 2) =
      -oddWave (oddPart v N) N (Real.pi - Real.pi * t / 2) := by
    rw [oddWave_antisymm, neg_neg]
  refine ⟨0, (oddWave (oddPart v N) N (Real.pi * t / 2)) ^ 2, sq_nonneg _, ?_⟩
  rw [hw, hc, excessCost_eq_tailMass hf ht ho.2 hbal,
    tailMass_of_antisymm hf t (oddWave_antisymm (oddPart v N) N)]
  exact oddWave_tail (oddPart v N) N ht

end SteklovOdd
