import FrontierArchive.Developed.DirectBasinClosure

set_option autoImplicit false

/-!
# Hard-first target after the direct basin reorganization

These interfaces retain one common source cutoff for every layer at a
requested accuracy. They do not assert a proof of actual Frontier smallness.
The finite layer goal uses true failure events and is noncomputable.
-/

noncomputable section
open scoped BigOperators

namespace CollatzHardFrontier

open CollatzBrutalChain CollatzHypothesisDischarge CollatzActualProfile
open CollatzDirectBasin

/-- One fixed cutoff and a finite collection of true arithmetic layer inequalities. -/
def DyadicLayerGoal (q N : ℕ) : Prop :=
  ∀ k : ℕ, k < K N → layerMass N k ≤ (1 / 2 : ℝ) ^ q

/-- Countable dyadic precision, with all layers sharing the same favorable cutoff. -/
def HardFrontier : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ DyadicLayerGoal q N

/-- Exact negation of cofinal smallness, not a new stronger obstruction. -/
def EventualPositiveLayerFloor : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → δ ≤ layerMax N

theorem DYADIC_GOAL_IFF_MAX_BOUND (q N : ℕ) :
    DyadicLayerGoal q N ↔ layerMax N ≤ (1 / 2 : ℝ) ^ q := by
  constructor
  · intro h
    exact (LAYER_MAX_LE_IFF N _).2 ⟨pow_nonneg (by norm_num) _, h⟩
  · intro h k _hk
    exact (LAYER_LE_MAX N k).trans h

theorem ACTUAL_FRONTIER_IFF_DYADIC_TARGET : ActualFrontier ↔ HardFrontier := by
  constructor
  · intro hFrontier q N₀
    have hPos : 0 < (1 / 2 : ℝ) ^ q := pow_pos (by norm_num) _
    rcases hFrontier ((1 / 2 : ℝ) ^ q) hPos N₀ with ⟨N, hN, hSmall⟩
    exact ⟨N, hN, (DYADIC_GOAL_IFF_MAX_BOUND q N).2 (le_of_lt hSmall)⟩
  · intro hTarget ε hε N₀
    rcases GEOMETRIC_SELECTOR_AFTER 1 (1 / 2) (by norm_num) (by norm_num)
        ε hε 0 with ⟨q, _hq, hqSmall⟩
    have hPow : (1 / 2 : ℝ) ^ q < ε := by simpa only [one_mul] using hqSmall
    rcases hTarget q N₀ with ⟨N, hN, hGoal⟩
    exact ⟨N, hN, lt_of_le_of_lt ((DYADIC_GOAL_IFF_MAX_BOUND q N).1 hGoal) hPow⟩

theorem ACTUAL_FRONTIER_IFF_NO_POSITIVE_FLOOR :
    ActualFrontier ↔ ¬ EventualPositiveLayerFloor := by
  classical
  constructor
  · intro hFrontier hFloor
    rcases hFloor with ⟨δ, hδ, N₀, hN₀⟩
    rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
    exact (not_lt_of_ge (hN₀ N hN)) hSmall
  · intro hNoFloor ε hε N₀
    by_contra hNone
    apply hNoFloor
    refine ⟨ε, hε, N₀, ?_⟩
    intro N hN
    apply le_of_not_gt
    intro hSmall
    exact hNone ⟨N, hN, hSmall⟩

theorem HARD_FRONTIER_PREDECESSOR_CLOSURE
    (hTarget : HardFrontier) (hPred : ActualPredecessorDensity) : Collatz :=
  ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    (ACTUAL_FRONTIER_IFF_DYADIC_TARGET.2 hTarget) hPred

theorem HARD_FRONTIER_IFF_COLLATZ
    (hPred : ActualPredecessorDensity) : HardFrontier ↔ Collatz := by
  constructor
  · intro hTarget
    exact HARD_FRONTIER_PREDECESSOR_CLOSURE hTarget hPred
  · intro hCollatz
    exact ACTUAL_FRONTIER_IFF_DYADIC_TARGET.1 (ACTUAL_FRONTIER_OF_COLLATZ hCollatz)

/-- A proposed computable bound must dominate every actual layer; its name alone
cannot supply this arithmetic proof. -/
def ActualLayerMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ N k : ℕ, k < K N → layerMass N k ≤ U N k

def CofinalDyadicMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    ∀ k : ℕ, k < K N → U N k ≤ (1 / 2 : ℝ) ^ q

theorem SOUND_MAJORANT_DISCHARGES_FRONTIER (U : ℕ → ℕ → ℝ)
    (hSound : ActualLayerMajorant U) (hSmall : CofinalDyadicMajorant U) :
    ActualFrontier := by
  apply ACTUAL_FRONTIER_IFF_DYADIC_TARGET.2
  intro q N₀
  rcases hSmall q N₀ with ⟨N, hN, hBound⟩
  refine ⟨N, hN, ?_⟩
  intro k hk
  exact (hSound N k hk).trans (hBound k hk)

/-! ## Test the quantifier relaxation before attempting an arithmetic proof -/

def leftSpike (N : ℕ) : ℝ := if N % 2 = 0 then 0 else 1

def rightSpike (N : ℕ) : ℝ := if N % 2 = 0 then 1 else 0

theorem LEFT_SPIKE_COFINALLY_ZERO (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ leftSpike N = 0 := by
  refine ⟨2 * N₀, by omega, ?_⟩
  have he : (2 * N₀) % 2 = 0 := by omega
  simp [leftSpike, he]

theorem RIGHT_SPIKE_COFINALLY_ZERO (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ rightSpike N = 0 := by
  refine ⟨2 * N₀ + 1, by omega, ?_⟩
  have he : (2 * N₀ + 1) % 2 ≠ 0 := by omega
  simp [rightSpike]

theorem ALTERNATING_MAX_ONE (N : ℕ) :
    max (leftSpike N) (rightSpike N) = 1 := by
  by_cases he : N % 2 = 0
  · norm_num [leftSpike, rightSpike, he]
  · norm_num [leftSpike, rightSpike, he]

/-- Separate favorable cutoffs for separate coordinates are insufficient.
This is an abstract two-coordinate example, not an arithmetic Collatz model. -/
theorem SEPARATE_COFINAL_ZERO_DOES_NOT_GIVE_COMMON_SMALLNESS :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
      ∃ N : ℕ, N₀ ≤ N ∧ max (leftSpike N) (rightSpike N) < ε) := by
  intro h
  rcases h (1 / 2) (by norm_num) 0 with ⟨N, _hN, hSmall⟩
  rw [ALTERNATING_MAX_ONE] at hSmall
  norm_num at hSmall

end CollatzHardFrontier
