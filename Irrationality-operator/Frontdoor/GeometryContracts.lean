import Frontdoor.Definitions

/-!
# Lower-level geometry interfaces

This file defines the precise open cylinder inputs. It does not assert that
they hold, nor does it assume FRONTDOOR. The main geometry task is to prove
`CriticalMeasureBridge`, then construct `InteriorGeometry b s` for the fixed
alphabets. All widths and counts are fixed by the FRONTDOOR definitions.
Static candidate only; not compiled.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

def prefixCount (b : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, alphabet b s j

/-- `weight b s n` is the paper's `w_(n+1)`. -/
def coverWidth (b : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  2 / ((weight b s n : ℝ) * (denom b n : ℝ))

structure InteriorGeometry (b : ℕ) (s : ℝ) : Prop where
  counts_positive : ∀ n, 0 < prefixCount b s n
  counts_step : ∀ n,
    prefixCount b s (n + 1) = prefixCount b s n * alphabet b s n
  width_positive : ∀ n, 0 < coverWidth b s n
  width_strictAnti : StrictAnti (coverWidth b s)
  width_tendsto : Filter.Tendsto (coverWidth b s) Filter.atTop (nhds 0)
  grid_width : ∀ n,
    coverWidth b s n ≤ 1 / (2 * (denom b n : ℝ))
  child_width : ∀ n,
    coverWidth b s n ≤ 4 * (alphabet b s n : ℝ) / (denom b (n + 1) : ℝ)
  covers : ∀ n, ∃ intervals : Fin (prefixCount b s n) → Set ℝ,
    H b s ⊆ ⋃ i, intervals i ∧
    ∀ i, Metric.ediam (intervals i) ≤ ENNReal.ofReal (coverWidth b s n)
  probability : ∃ ν : MeasureTheory.Measure ℝ,
    ν Set.univ = 1 ∧ ν (H b s) = 1 ∧
    ∀ n : ℕ, ∀ a ℓ : ℝ, 0 ≤ ℓ →
      ν (Set.Icc a (a + ℓ)) ≤
        ENNReal.ofReal
          ((ℓ * (denom b n : ℝ) + 2) / (prefixCount b s n : ℝ))
  critical_balance : ∃ c C : ℝ, ∃ n₀ : ℕ,
    0 < c ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      c ≤ (prefixCount b s n : ℝ) * coverWidth b s n ^ s ∧
      (prefixCount b s n : ℝ) * coverWidth b s n ^ s ≤ C

/-- The central open bridge, kept as a proposition rather than an axiom.
The proof uses the interval count at two adjacent scales, interval enclosure
for arbitrary small-diameter sets, and finite cylinder covers. -/
def CriticalMeasureBridge : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ s : ℝ, 0 < s → s < 1 →
    InteriorGeometry b s →
      0 < MeasureTheory.Measure.hausdorffMeasure s (H b s) ∧
      MeasureTheory.Measure.hausdorffMeasure s (H b s) < ⊤

end NumberTheory.Frontdoor
