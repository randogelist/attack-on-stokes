import Spine.SeriesScreen
import Spine.TailBalance
import Spine.HalfRational

/-! Only vectors passing both strict size tests and escaping the proved
cutoff cases need a separate upper-tail estimate. -/

namespace SteklovOdd

open Set

def UnresolvedTrace (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  oddCosRecip t * halfCost v N < halfNormSq v N ∧
  oddCosRecip t * halfCost v N < halfEnvelope v N ^ 2 * (Real.pi * t) ∧
  ¬ OrderedOdd v N ∧
  ¬ (N = 2 ∧ t ≤ 1 / 2 ∧ 4 * |v 1| ≤ |v 0|) ∧
  ¬ (AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi) ∧ TailBalance v N t)

theorem excess_of_screened {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : ¬ UnresolvedTrace t v N) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N := by
  rcases le_or_gt (halfNormSq v N) (oddCosRecip t * halfCost v N) with h₀ | h₀
  · exact ⟨0, 0, le_rfl, (excess_zero v N t).le.trans h₀⟩
  rcases le_or_gt (halfEnvelope v N ^ 2 * (Real.pi * t))
      (oddCosRecip t * halfCost v N) with h₁ | h₁
  · exact ⟨0, _, sq_nonneg _, (excess_envelope v N t).le.trans h₁⟩
  by_cases ho : OrderedOdd v N
  · exact orderedOdd_excess v N ht ho
  by_cases hp : N = 2 ∧ t ≤ 1 / 2 ∧ 4 * |v 1| ≤ |v 0|
  · rw [hp.1]
    exact pairSeries_excess v ht hp.2.1 hp.2.2
  by_cases hb : AntitoneOn (halfSeries v N) (Icc (0 : ℝ) Real.pi) ∧ TailBalance v N t
  · exact balanced_excess v N ht hb.1 hb.2
  exact False.elim (h ⟨h₀, h₁, ho, hp, hb⟩)

end SteklovOdd
