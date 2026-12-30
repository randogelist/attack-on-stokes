import FrontierArchive.Crown.FrontierA
import FrontierArchive.Crown.SuperdyadicAnchor

/-!
Ordinary-counting localization at the actual superdyadic endpoints. No harmonic
array or harmonic-to-counting identification is used in this file.
-/

namespace CollatzHalfHeight

theorem lowerNull_of_vanishing_difference
    (f g : ℕ → ℝ)
    (hDifference : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j, J ≤ j → |f j - g j| < ε)
    (hg : LowerNull g) : LowerNull f := by
  intro ε hε J
  have hHalf : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨J₀, hJ₀⟩ := hDifference (ε / 2) hHalf
  obtain ⟨j, hj, hSmall⟩ := hg (ε / 2) hHalf (max J J₀)
  refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
  have hClose := (abs_lt.mp (hJ₀ j (le_trans (le_max_right _ _) hj))).2
  linarith

theorem LOWER_NULL_VANISHING_DIFFERENCE_IFF
    (f g : ℕ → ℝ)
    (hDifference : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
      ∀ j, J ≤ j → |f j - g j| < ε) :
    LowerNull f ↔ LowerNull g := by
  constructor
  · intro hf
    apply lowerNull_of_vanishing_difference g f ?_ hf
    intro ε hε
    obtain ⟨J, hJ⟩ := hDifference ε hε
    refine ⟨J, ?_⟩
    intro j hj
    simpa only [abs_sub_comm] using hJ j hj
  · exact lowerNull_of_vanishing_difference f g hDifference

/-- Block lower nullity is equivalent to lower nullity along upper endpoints. -/
theorem SUPERDYADIC_BLOCK_ENDPOINT_LOWER_NULL_IFF
    (X : ℕ → ℕ) (A : Set ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    LowerNull (Superdyadic.blockCountingDensity X A) ↔
      LowerNull (Superdyadic.globalCountingDensity X A) := by
  apply LOWER_NULL_VANISHING_DIFFERENCE_IFF
  intro ε hε
  obtain ⟨J, hJ⟩ := Superdyadic.counting_localizes_uniformly X hX0 hrec ε hε
  refine ⟨J, ?_⟩
  intro j hj
  simpa only [abs_sub_comm] using hJ j hj A

/-- Arbitrarily large ordinary counting cutoffs have arbitrarily small density. -/
def NaturalCountingLowerNull (A : Set ℕ) : Prop :=
  LowerNull (fun N => Superdyadic.countingDensity A (Finset.range N))

/-- Superdyadic endpoints tend to infinity, so endpoint lower nullity suffices. -/
theorem SUPERDYADIC_ENDPOINT_TO_NATURAL_LOWER_NULL
    (X : ℕ → ℕ) (A : Set ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hEndpoint : LowerNull (Superdyadic.globalCountingDensity X A)) :
    NaturalCountingLowerNull A := by
  intro ε hε N₀
  obtain ⟨j, hj, hSmall⟩ := hEndpoint ε hε N₀
  refine ⟨X (j + 1), ?_, ?_⟩
  · have hGrowth := Superdyadic.index_add_four_le_scale X hX0 hrec (j + 1)
    omega
  · exact hSmall

/-- The actual superdyadic counting anchor discharges endpoint localization. -/
theorem SUPERDYADIC_BLOCK_TO_NATURAL_LOWER_NULL
    (X : ℕ → ℕ) (A : Set ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hBlock : LowerNull (Superdyadic.blockCountingDensity X A)) :
    NaturalCountingLowerNull A := by
  apply SUPERDYADIC_ENDPOINT_TO_NATURAL_LOWER_NULL X A hX0 hrec
  exact (SUPERDYADIC_BLOCK_ENDPOINT_LOWER_NULL_IFF X A hX0 hrec).1 hBlock

/-- Counting Frontier A followed by the actual superdyadic localization theorem. -/
theorem COUNTING_FRONTIER_A_SUPERDYADIC_LOWER_NULL
    (X : ℕ → ℕ) (A : Set ℕ) (c : ℕ → ℕ → ℝ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (hFixed : ∀ k, Filter.Tendsto (c k) Filter.atTop (nhds 0))
    (hFrontier : CountingFrontierA c)
    (hExhaustion : ∀ j, ∃ k, c k j = Superdyadic.blockCountingDensity X A j) :
    NaturalCountingLowerNull A := by
  apply SUPERDYADIC_BLOCK_TO_NATURAL_LOWER_NULL X A hX0 hrec
  exact COUNTING_FRONTIER_A_LOWER_NULL _ c hFixed hFrontier hExhaustion

end CollatzHalfHeight
