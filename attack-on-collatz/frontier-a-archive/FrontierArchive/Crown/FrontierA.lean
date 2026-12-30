import FrontierArchive.Imports

/-!
Frontier A is an explicit interchange input. It is not supplied by fixed-depth
limits. The ENNReal formulation can be used with the original harmonic array.
The real counting formulation below is separate: no identification of harmonic
transport with ordinary counting is made.
-/

open Filter
open scoped Topology ENNReal

namespace CollatzHalfHeight

/-- The frozen operator-interchange frontier, on a complete ordered codomain. -/
def FrontierAInterchange (a : ℕ → ℕ → ℝ≥0∞) : Prop :=
  Filter.liminf (fun j => ⨆ k, a k j) atTop ≤
    ⨆ k, Filter.liminf (a k) atTop

/-- The interchange remains an explicit hypothesis. -/
theorem FRONTIER_A_ZERO_CONDITIONAL
    (a : ℕ → ℕ → ℝ≥0∞)
    (hFixed : ∀ k, Filter.liminf (a k) atTop = 0)
    (hFrontier : FrontierAInterchange a) :
    Filter.liminf (fun j => ⨆ k, a k j) atTop = 0 := by
  apply le_antisymm
  · calc
      Filter.liminf (fun j => ⨆ k, a k j) atTop
          ≤ ⨆ k, Filter.liminf (a k) atTop := hFrontier
      _ = 0 := by simp [hFixed]
  · exact bot_le

/-- Arbitrarily late values are arbitrarily small. -/
def LowerNull (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ f j < ε

/-- The zero-limit specialization of Frontier A for an ordinary-counting array.
This is a hypothesis about the whole array, not a consequence of its premise.
-/
def CountingFrontierA (c : ℕ → ℕ → ℝ) : Prop :=
  (∀ k, Tendsto (c k) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → ∀ J : ℕ,
      ∃ j : ℕ, J ≤ j ∧ ∀ k : ℕ, c k j < ε

theorem lowerNull_of_le {f g : ℕ → ℝ}
    (hLe : ∀ j, f j ≤ g j) (hg : LowerNull g) : LowerNull f := by
  intro ε hε J
  obtain ⟨j, hj, hgε⟩ := hg ε hε J
  exact ⟨j, hj, lt_of_le_of_lt (hLe j) hgε⟩

theorem lowerNull_of_tendsto_zero {f : ℕ → ℝ}
    (hLimit : Tendsto f atTop (𝓝 0)) : LowerNull f := by
  intro ε hε J
  have hEventually : ∀ᶠ j in atTop, f j < ε :=
    (tendsto_order.1 hLimit).2 ε hε
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hEventually
  exact ⟨max J J₀, le_max_left _ _, hJ₀ _ (le_max_right _ _)⟩

/-- A vanishing nonnegative shallow contribution can be removed in LowerNull. -/
theorem LOWER_NULL_TAIL_EQUIVALENCE
    (b tail error : ℕ → ℝ)
    (hDifferenceNonnegative : ∀ j, 0 ≤ b j - tail j)
    (hDifferenceBound : ∀ j, b j - tail j ≤ error j)
    (hError : Tendsto error atTop (𝓝 0)) :
    LowerNull b ↔ LowerNull tail := by
  constructor
  · intro hb
    apply lowerNull_of_le (g := b) ?_ hb
    intro j
    linarith [hDifferenceNonnegative j]
  · intro hTail ε hε J
    have hHalf : (0 : ℝ) < ε / 2 := by linarith
    have hEventually : ∀ᶠ j in atTop, error j < ε / 2 :=
      (tendsto_order.1 hError).2 (ε / 2) hHalf
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hEventually
    obtain ⟨j, hj, hTailSmall⟩ := hTail (ε / 2) hHalf (max J J₀)
    have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
    have hjJ₀ : J₀ ≤ j := le_trans (le_max_right _ _) hj
    refine ⟨j, hjJ, ?_⟩
    have hErrorSmall := hJ₀ j hjJ₀
    linarith [hDifferenceBound j]

/-- Finite exhaustion turns the explicit counting interchange into lower nullity.
In a block application, c k j counts starts with odd-step count at most k.
-/
theorem COUNTING_FRONTIER_A_LOWER_NULL
    (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hFixed : ∀ k, Tendsto (c k) atTop (𝓝 0))
    (hFrontier : CountingFrontierA c)
    (hExhaustion : ∀ j, ∃ k, c k j = b j) : LowerNull b := by
  intro ε hε J
  obtain ⟨j, hj, hAll⟩ := hFrontier hFixed ε hε J
  obtain ⟨k, hk⟩ := hExhaustion j
  exact ⟨j, hj, hk ▸ hAll k⟩

/-- The finite-depth supremum is the total when every block is finitely exhausted. -/
theorem COUNTING_DEPTH_SUPREMUM
    (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hLe : ∀ k j, c k j ≤ b j)
    (hExhaustion : ∀ j, ∃ k, c k j = b j) (j : ℕ) :
    (⨆ k, c k j) = b j := by
  have hBdd : BddAbove (Set.range (fun k => c k j)) := by
    refine ⟨b j, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hLe k j
  apply le_antisymm
  · exact ciSup_le (fun k => hLe k j)
  · obtain ⟨k, hk⟩ := hExhaustion j
    rw [← hk]
    exact le_ciSup hBdd k

/-- With finite exhaustion, the counting frontier has exactly the desired force.
This equivalence does not prove either side for the actual Collatz array.
-/
theorem COUNTING_FRONTIER_A_IFF_LOWER_NULL
    (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hFixed : ∀ k, Tendsto (c k) atTop (𝓝 0))
    (hLe : ∀ k j, c k j ≤ b j)
    (hExhaustion : ∀ j, ∃ k, c k j = b j) :
    CountingFrontierA c ↔ LowerNull b := by
  constructor
  · exact fun h => COUNTING_FRONTIER_A_LOWER_NULL b c hFixed h hExhaustion
  · intro hNull _ ε hε J
    obtain ⟨j, hj, hSmall⟩ := hNull ε hε J
    exact ⟨j, hj, fun k => lt_of_le_of_lt (hLe k j) hSmall⟩

/-- A positive eventual lower bound is incompatible with lower nullity. -/
theorem LOWER_NULL_EXCLUDES_POSITIVE_LOWER_BOUND
    (b : ℕ → ℝ) (hNull : LowerNull b) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ j, J ≤ j → c ≤ b j := by
  rintro ⟨c, hc, J, hLower⟩
  obtain ⟨j, hj, hSmall⟩ := hNull c hc J
  exact (not_lt_of_ge (hLower j hj)) hSmall

/-- The positive-lower-density input remains explicit and separate. -/
theorem LOWER_NULL_DENSITY_CONTRADICTION
    (Bad : Prop) (b : ℕ → ℝ)
    (hPositiveLower : Bad →
      ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ j, J ≤ j → c ≤ b j)
    (hNull : LowerNull b) : ¬ Bad := by
  intro hBad
  exact LOWER_NULL_EXCLUDES_POSITIVE_LOWER_BOUND b hNull (hPositiveLower hBad)

/--
Combined scalar deployment. CROWN and the Green bound supply the vanishing
shallow error in an application; superdyadic localization supplies the block
normalization and positive-lower-density transfer. Frontier A is still required.
-/
theorem FRONTIER_A_CROWN_SUPERDYADIC_DEPLOYMENT
    (Bad : Prop) (b tail error : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hFixed : ∀ k, Tendsto (c k) atTop (𝓝 0))
    (hFrontier : CountingFrontierA c)
    (hExhaustion : ∀ j, ∃ k, c k j = b j)
    (hDifferenceNonnegative : ∀ j, 0 ≤ b j - tail j)
    (hDifferenceBound : ∀ j, b j - tail j ≤ error j)
    (hError : Tendsto error atTop (𝓝 0))
    (hPositiveLower : Bad →
      ∃ q : ℝ, 0 < q ∧ ∃ J : ℕ, ∀ j, J ≤ j → q ≤ b j) :
    LowerNull b ∧ LowerNull tail ∧ ¬ Bad := by
  have hb := COUNTING_FRONTIER_A_LOWER_NULL b c hFixed hFrontier hExhaustion
  have ht := (LOWER_NULL_TAIL_EQUIVALENCE b tail error
    hDifferenceNonnegative hDifferenceBound hError).1 hb
  exact ⟨hb, ht, LOWER_NULL_DENSITY_CONTRADICTION Bad b hPositiveLower hb⟩

/-- The diagonal example isolates the missing uniformity. -/
def diagonalArray (k j : ℕ) : ℝ := if j ≤ k then 1 else 0

theorem diagonalArray_fixed_tendsto (k : ℕ) :
    Tendsto (diagonalArray k) atTop (𝓝 0) := by
  have hEventually : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] diagonalArray k := by
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj
    have hNot : ¬ j ≤ k := by omega
    simp [diagonalArray, hNot]
  exact tendsto_const_nhds.congr' hEventually

theorem diagonalArray_exhausts_one (j : ℕ) :
    ∃ k, diagonalArray k j = 1 := by
  exact ⟨j, by simp [diagonalArray]⟩

theorem FIXED_DEPTH_DECAY_DOES_NOT_SUPPLY_FRONTIER_A :
    ¬ CountingFrontierA diagonalArray := by
  intro hFrontier
  obtain ⟨j, _, hAll⟩ :=
    hFrontier diagonalArray_fixed_tendsto (1 / 2) (by norm_num) 0
  have h := hAll j
  norm_num [diagonalArray] at h

end CollatzHalfHeight
