import FrontierArchive.Crown.CanonicalCounting
import FrontierArchive.Crown.BlockBudget
import FrontierArchive.Crown.FrontierLocalization
import FrontierArchive.Crown.CrownGreenBridge

open Filter
open scoped Topology BigOperators

noncomputable section

namespace CollatzHalfHeight

def geometricError (X : ℕ → ℕ) (C q : ℝ) (p j : ℕ) : ℝ :=
  (168 * C / (q - 1)) * (6 * (q / Real.sqrt 2) ^ p) ^ (X j / p)

/-- The actual bad-start short sector, rooted at its attained orbit minima. -/
theorem CANONICAL_SHORT_BLOCK_BOUND
    (X : ℕ → ℕ) (C q : ℝ) (p j : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hRoot : RootShellPowerBound C q) :
    shallowDensity X (X j / p) j ≤ geometricError X C q p j := by
  classical
  have hSub : oddShort (badSlice (X j)) hitTime (X j / p) ⊆ badSlice (X j) := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  apply SHORT_BLOCK_GEOMETRIC_BOUND
    (oddShort (badSlice (X j)) hitTime (X j / p)) (rootCarrier (X j))
    hitTime rho (X j) p C q (Superdyadic.scale_four_le X hX0 hrec j)
    hC hq hqUpper
  · intro n hn
    exact (badSlice_bad (hSub hn)).1
  · intro m hm
    exact rootCarrier_positive hm
  · intro m hm
    exact rootCarrier_range hm
  · intro n hn
    exact minimum_lands_in_carrier (hSub hn)
  · intro n hn
    exact minimum_firstHit n
  · intro n hn
    exact (badSlice_range (hSub hn)).le
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · exact hRoot (X j)

theorem superdyadic_scale_tendsto
    (X : ℕ → ℕ) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) : Tendsto X atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  have hGrow := Superdyadic.index_add_four_le_scale X hX0 hrec j
  omega

theorem GEOMETRIC_ERROR_TENDSTO_ZERO
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hq0 : 0 ≤ q) (hp : 0 < p)
    (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1) :
    Tendsto (geometricError X C q p) atTop (𝓝 0) := by
  have hGamma0 : (0 : ℝ) ≤ 6 * (q / Real.sqrt 2) ^ p := by positivity
  have hPower : Tendsto (fun R : ℕ =>
      (6 * (q / Real.sqrt 2) ^ p) ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hGamma0 hBudget
  have hQuotient : Tendsto (fun j => X j / p) atTop atTop :=
    (nat_quotient_tendsto_atTop p hp).comp (superdyadic_scale_tendsto X hX0 hrec)
  have h := (hPower.comp hQuotient).const_mul (168 * C / (q - 1))
  unfold geometricError
  simpa only [Function.comp_apply, mul_zero] using h

/-- Fixed odd-depth ordinary-counting decay follows from the root-count input.
No Tao-to-ordinary-counting conversion is used. -/
theorem CANONICAL_FIXED_DEPTH_DECAY
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hp : 0 < p) (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1)
    (hRoot : RootShellPowerBound C q) :
    ∀ k, Tendsto (shallowDensity X k) atTop (𝓝 0) := by
  intro k
  have hError := GEOMETRIC_ERROR_TENDSTO_ZERO X C q p hX0 hrec (by linarith) hp hBudget
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hEventually : ∀ᶠ j in atTop, geometricError X C q p j < ε :=
    (tendsto_order.1 hError).2 ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hEventually
  refine ⟨max J (k * p), ?_⟩
  intro j hj
  have hjJ := le_trans (le_max_left J (k * p)) hj
  have hjK := le_trans (le_max_right J (k * p)) hj
  have hGrow := Superdyadic.index_add_four_le_scale X hX0 hrec j
  have hk : k ≤ X j / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hL := Superdyadic.scale_four_le X hX0 hrec j
  have hBound := (shallowDensity_mono X j hL hk).trans
    (CANONICAL_SHORT_BLOCK_BOUND X C q p j hX0 hrec hC hq hqUpper hRoot)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (shallowDensity_nonneg X k j hL)]
  exact hBound.trans_lt (hJ j hjJ)

theorem CANONICAL_SHORT_LONG_GEOMETRIC_GAP
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hRoot : RootShellPowerBound C q) :
    ∀ j, 0 ≤ badDensity X j - movingTail X p j ∧
      badDensity X j - movingTail X p j ≤ geometricError X C q p j := by
  intro j
  rw [EXACT_CROWN_SHORT_LONG_DENSITY]
  exact ⟨shallowDensity_nonneg X _ j (Superdyadic.scale_four_le X hX0 hrec j),
    CANONICAL_SHORT_BLOCK_BOUND X C q p j hX0 hrec hC hq hqUpper hRoot⟩

/-- The precise remaining counting frontier is equivalent to the moving
odd-step tail. Neither side of this equivalence is asserted unconditionally. -/
theorem CANONICAL_FRONTIER_A_IFF_MOVING_TAIL
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hp : 0 < p) (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1)
    (hRoot : RootShellPowerBound C q) :
    CountingFrontierA (shallowDensity X) ↔ LowerNull (movingTail X p) := by
  have hFixed := CANONICAL_FIXED_DEPTH_DECAY X C q p hX0 hrec hC hq hqUpper hp hBudget hRoot
  have hLe : ∀ k j, shallowDensity X k j ≤ badDensity X j := by
    intro k j
    exact shallowDensity_le_badDensity X k j (Superdyadic.scale_four_le X hX0 hrec j)
  have hGap := CANONICAL_SHORT_LONG_GEOMETRIC_GAP X C q p hX0 hrec hC hq hqUpper hRoot
  have hError := GEOMETRIC_ERROR_TENDSTO_ZERO X C q p hX0 hrec (by linarith) hp hBudget
  exact (COUNTING_FRONTIER_A_IFF_LOWER_NULL (badDensity X) (shallowDensity X)
    hFixed hLe (SHALLOW_DENSITY_FINITE_EXHAUSTION X)).trans
      (LOWER_NULL_TAIL_EQUIVALENCE (badDensity X) (movingTail X p)
        (geometricError X C q p) (fun j => (hGap j).1) (fun j => (hGap j).2) hError)

/-- Complete ordinary-counting deployment, conditional on the remaining
Frontier A input and root-cardinality estimate. -/
theorem FRONTIER_A_CROWN_SUPERDYADIC_DEPLOYED
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hp : 0 < p) (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1)
    (hRoot : RootShellPowerBound C q)
    (hFrontier : CountingFrontierA (shallowDensity X)) :
    LowerNull (movingTail X p) ∧ NaturalCountingLowerNull badSet := by
  have hTail := (CANONICAL_FRONTIER_A_IFF_MOVING_TAIL X C q p hX0 hrec
    hC hq hqUpper hp hBudget hRoot).1 hFrontier
  have hFixed := CANONICAL_FIXED_DEPTH_DECAY X C q p hX0 hrec hC hq hqUpper hp hBudget hRoot
  have hBad := COUNTING_FRONTIER_A_LOWER_NULL (badDensity X) (shallowDensity X)
    hFixed hFrontier (SHALLOW_DENSITY_FINITE_EXHAUSTION X)
  have hBlock : LowerNull (Superdyadic.blockCountingDensity X badSet) := by
    have hEq : badDensity X = Superdyadic.blockCountingDensity X badSet := by
      funext j
      exact BAD_DENSITY_IS_SUPERDYADIC_COUNTING X hX0 hrec j
    rwa [hEq] at hBad
  exact ⟨hTail, SUPERDYADIC_BLOCK_TO_NATURAL_LOWER_NULL X badSet hX0 hrec hBlock⟩

/-- Exact external positive-lower-density input required for the last step. -/
def MazurLowerDensityInput : Prop :=
  (∃ n, Bad n) → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    c ≤ Superdyadic.countingDensity badSet (Finset.range X)

theorem LOWER_NULL_COLLATZ_CONDITIONAL
    (hMazur : MazurLowerDensityInput) (hNull : NaturalCountingLowerNull badSet) :
    Collatz := by
  rw [collatz_iff_bad_empty]
  intro n hn
  obtain ⟨c, hc, N, hLower⟩ := hMazur ⟨n, hn⟩
  obtain ⟨X, hX, hSmall⟩ := hNull c hc N
  exact (not_lt_of_ge (hLower X hX)) hSmall

theorem FRONTIER_A_CROWN_SUPERDYADIC_COLLATZ_CONDITIONAL
    (X : ℕ → ℕ) (C q : ℝ) (p : ℕ)
    (hX0 : 4 ≤ X 0) (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hp : 0 < p) (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1)
    (hRoot : RootShellPowerBound C q)
    (hFrontier : CountingFrontierA (shallowDensity X))
    (hMazur : MazurLowerDensityInput) : Collatz := by
  exact LOWER_NULL_COLLATZ_CONDITIONAL hMazur
    (FRONTIER_A_CROWN_SUPERDYADIC_DEPLOYED X C q p hX0 hrec hC hq hqUpper
      hp hBudget hRoot hFrontier).2

end CollatzHalfHeight
