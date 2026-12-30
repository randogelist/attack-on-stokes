import CollatzDeltaOne.ShortCut.Average.Spine.Strips

/-!
The deterministic checkpoint argument in (9)--(11). The finite prefix
budgets are enough. The Fourier comparison is required only when the
mass at the earlier stop is at most two. The proof establishes that
condition before using the comparison at each new index.
-/

namespace CollatzDeltaOne.ShortCut.Average

open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Abstract rank data. In the application r is the rank grid, h is the
earlier odd stop, P and M are the masses at these two sites, and G j i
uses the tests through stop j with legality through rank i. -/
structure CheckpointBounds (r h : ℕ → ℕ) (P M : ℕ → ℝ)
    (G : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) : Prop where
  growth : ∀ j, r j < r (j+1)
  before : ∀ j, h j < r j
  atStop : ∀ j, P j = G j (h j)
  atRank : ∀ j, M j = G j (r j)
  initial : (59 : ℝ)/100 ≤ G 0 (r 0) ∧ G 0 (r 0) ≤ 1
  early : ∀ j, h j ≤ r 0 → G j (h j) ≤ 1
  dropTests : ∀ a j, a < j → r a ≤ h j → h j < r (a+1) →
    G j (h j) ≤ G a (h j)
  compare : ∀ j, P j ≤ 2 → ∀ i, r j ≤ i → i ≤ r (j+1) →
    |G j i - M j| ≤ b j
  newTest : ∀ j, 0 ≤ G j (r (j+1)) - M (j+1) ∧
    G j (r (j+1)) - M (j+1) ≤ c j
  budgetB : ∀ n : ℕ, (∑ a ∈ range n, b a) ≤ (15 : ℝ)/100
  budgetC : ∀ n : ℕ, (∑ a ∈ range n, c a) ≤ (1 : ℝ)/100

namespace CheckpointBounds

variable {r h : ℕ → ℕ} {P M : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}

/-- The interval containing i can be found before any given larger
grid value. Finding this interval needs no infinite supremum. -/
private theorem bracket {i j : ℕ} (h0 : r 0 ≤ i) (hj : i < r j) :
    ∃ a < j, r a ≤ i ∧ i < r (a+1) := by
  induction j with
  | zero => exact (not_lt_of_ge h0 hj).elim
  | succ j ih =>
    by_cases ht : i < r j
    · obtain ⟨a,ha,hl,hu⟩ := ih ht
      exact ⟨a, lt_trans ha (Nat.lt_succ_self j), hl, hu⟩
    · exact ⟨j, Nat.lt_succ_self _, le_of_not_gt ht, hj⟩

/-- Simultaneous strong induction. The proof of the bound for P j only
calls compare at a strictly smaller index. The two bounds for M (j+1)
charge the cost c j only on the lower side. -/
theorem bootstrap (H : CheckpointBounds r h P M G b c) (j : ℕ) :
    P j ≤ 2 ∧
    M j ≤ 1 + (∑ a ∈ range j, b a) ∧
    (59 : ℝ)/100 - (∑ a ∈ range j, b a) - (∑ a ∈ range j, c a) ≤ M j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    constructor
    · rw [H.atStop j]
      by_cases hj : h j ≤ r 0
      · exact (H.early j hj).trans (by norm_num)
      obtain ⟨a,ha,hl,hu⟩ := bracket (r := r) (not_le.mp hj).le (H.before j)
      obtain ⟨hp,hm,_⟩ := ih a ha
      have hdrop := H.dropTests a j ha hl hu
      have hcomp := (abs_le.mp (H.compare a hp (h j) hl hu.le)).2
      have hb := H.budgetB (a+1)
      rw [sum_range_succ] at hb
      linarith only [hdrop, hcomp, hm, hb]
    · cases j with
      | zero =>
        rw [H.atRank 0]
        simpa using And.intro H.initial.2 H.initial.1
      | succ j =>
        obtain ⟨hp,hup,hlo⟩ := ih j (Nat.lt_succ_self _)
        obtain ⟨hleft,hright⟩ :=
          abs_le.mp (H.compare j hp (r (j+1)) (H.growth j).le (le_refl _))
        obtain ⟨hnon,hcost⟩ := H.newTest j
        simp only [sum_range_succ]
        constructor
        · linarith only [hup, hright, hnon]
        · linarith only [hlo, hleft, hcost]

/-- Every intermediate rank enjoys the lower bound (11), including
the right endpoint before the next test is imposed. -/
theorem intermediate (H : CheckpointBounds r h P M G b c) {j i : ℕ}
    (hl : r j ≤ i) (hu : i ≤ r (j+1)) :
    (43 : ℝ)/100 ≤ G j i := by
  obtain ⟨hp,_,hm⟩ := H.bootstrap j
  have hc := (abs_le.mp (H.compare j hp i hl hu)).1
  have hb := H.budgetB (j+1)
  rw [sum_range_succ] at hb
  linarith only [hm, hc, hb, H.budgetC j]

theorem covers (H : CheckpointBounds r h P M G b c) (k : ℕ) (hk : r 0 ≤ k) :
    ∃ j, r j ≤ k ∧ k < r (j+1) := by
  have hgrid : ∀ n, n ≤ r n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (H.growth n))
  obtain ⟨j,_,hl,hu⟩ := bracket (r := r) hk
    (lt_of_lt_of_le (Nat.lt_succ_self k) (hgrid (k+1)))
  exact ⟨j,hl,hu⟩

/-- The two terminal inputs are the cost of discarding T_k ≥ 8k and
the injection of the retained stopped words into the ordinary strip.
The arithmetic lower bound for that strip is a conclusion. -/
theorem stripBound (H : CheckpointBounds r h P M G b c)
    {s k₀ : ℕ} (hstart : r 0 ≤ k₀) (retained : ℕ → ℕ → ℝ)
    (tail : ∀ j k, k₀ ≤ k → r j ≤ k → k < r (j+1) →
      G j k - retained j k ≤ (1 : ℝ)/100)
    (transfer : ∀ j k, k₀ ≤ k → r j ≤ k → k < r (j+1) →
      retained j k ≤ strip s k) :
    StripBound s k₀ := by
  intro k hk
  obtain ⟨j,hl,hu⟩ := H.covers k (hstart.trans hk)
  have hgood := H.intermediate hl hu.le
  have htail := tail j k hk hl hu
  have htransfer := transfer j k hk hl hu
  linarith only [hgood, htail, htransfer]

end CheckpointBounds
end CollatzDeltaOne.ShortCut.Average
