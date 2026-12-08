import MasterPackage.DiagonalDefectEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.SlowUniformDiagonal

/-!
SOURCE ONLY — UNCOMPILED.
Countably many pointwise convergent errors admit a common nondecreasing
unbounded task budget B(X) <= X. At a given X, every task up to B(X) is
accurate at EVERY later evaluation cutoff Y >= X. The construction uses
the actual eventual thresholds; it does not assert an effective rate.
This is different from selecting a favorable cofinal subsequence.
-/

def stageError (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)^2

theorem stageError_pos (k : ℕ) : 0 < stageError k := by
  unfold stageError
  positivity

theorem stageError_tendsto_zero :
    Tendsto stageError atTop (𝓝 (0 : ℝ)) := by
  have h : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ)+1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [stageError, div_pow] using h.pow 2

/-- Each increment is admitted only after the next stage threshold. -/
def slowBudget (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | X+1 =>
      if T (slowBudget T X + 1) ≤ X+1 then
        slowBudget T X + 1
      else slowBudget T X

theorem slowBudget_step (T : ℕ → ℕ) (X : ℕ) :
    slowBudget T X ≤ slowBudget T (X+1) := by
  simp only [slowBudget]
  split <;> omega

theorem slowBudget_monotone (T : ℕ → ℕ) :
    Monotone (slowBudget T) :=
  monotone_nat_of_le_succ (slowBudget_step T)

theorem slowBudget_le_self (T : ℕ → ℕ) (X : ℕ) :
    slowBudget T X ≤ X := by
  induction X with
  | zero => simp [slowBudget]
  | succ X ih =>
    simp only [slowBudget]
    split <;> omega

/-- A positive attained stage has passed its own actual threshold. -/
theorem slowBudget_threshold (T : ℕ → ℕ) (X : ℕ)
    (hX : 0 < slowBudget T X) :
    T (slowBudget T X) ≤ X := by
  induction X with
  | zero => simp [slowBudget] at hX
  | succ X ih =>
    by_cases h : T (slowBudget T X+1) ≤ X+1
    · simpa only [slowBudget, if_pos h] using h
    · have hp : 0 < slowBudget T X := by
        simpa only [slowBudget, if_neg h] using hX
      have hh := ih hp
      simpa only [slowBudget, if_neg h] using hh.trans (Nat.le_succ X)

/-- Every fixed stage is eventually reached, even for arbitrarily large
thresholds. No monotonicity of the thresholds is required. -/
theorem slowBudget_cofinal (T : ℕ → ℕ) :
    Tendsto (slowBudget T) atTop atTop := by
  have hReach : ∀ k : ℕ, ∃ X : ℕ, k ≤ slowBudget T X := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := ih
      let X := max N (T (k+1))
      have hk : k ≤ slowBudget T X :=
        hN.trans (slowBudget_monotone T (le_max_left _ _))
      by_cases h : k+1 ≤ slowBudget T X
      · exact ⟨X,h⟩
      · have heq : slowBudget T X = k := by omega
        have hThreshold : T (slowBudget T X+1) ≤ X+1 := by
          rw [heq]
          exact (le_max_right N (T (k+1))).trans (Nat.le_succ X)
        refine ⟨X+1, ?_⟩
        simp only [slowBudget, if_pos hThreshold, heq]
  apply tendsto_atTop.2
  intro k
  obtain ⟨N,hN⟩ := hReach k
  exact eventually_atTop.2 ⟨N, fun X hX =>
    hN.trans (slowBudget_monotone T hX)⟩

/-- Any collection of eventually valid stage laws has a common moving
stage, valid at every later evaluation cutoff. -/
theorem EXISTS_SLOW_STAGE_SCHEDULE
    (Good : ℕ → ℕ → Prop)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → Good k Y) :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
      (∀ X : ℕ, B X ≤ X) ∧
      ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y → Good (B X) Y := by
  classical
  choose T hT using h
  refine ⟨slowBudget T, slowBudget_monotone T, slowBudget_cofinal T,
    slowBudget_le_self T, ?_⟩
  filter_upwards [(tendsto_atTop.1 (slowBudget_cofinal T)) 1] with X hX
  intro Y hXY
  exact hT (slowBudget T X) Y
    ((slowBudget_threshold T X (by omega)).trans hXY)

theorem finite_prefix_eventually (p : ℕ → ℕ → Prop)
    (h : ∀ i : ℕ, ∀ᶠ X : ℕ in atTop, p i X) :
    ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i : ℕ, i ≤ k → p i X := by
  intro k
  induction k with
  | zero =>
    filter_upwards [h 0] with X hX
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact hX
  | succ k ih =>
    filter_upwards [ih, h (k+1)] with X hPrev hNext
    intro i hi
    by_cases hle : i ≤ k
    · exact hPrev i hle
    · have he : i = k+1 := by omega
      subst i
      exact hNext

/-- Uniform smallness on the admitted growing prefix of tasks, with all
future evaluation cutoffs covered by the same budget at X. -/
def SlowUniform (E : ℕ → ℕ → ℝ) (B : ℕ → ℕ) : Prop :=
  Monotone B ∧ Tendsto B atTop atTop ∧ (∀ X : ℕ, B X ≤ X) ∧
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
      ∀ i : ℕ, i ≤ B X → |E i Y| ≤ stageError (B X)

theorem POINTWISE_ZERO_TO_SLOW_UNIFORM
    (E : ℕ → ℕ → ℝ)
    (h : ∀ i : ℕ, Tendsto (E i) atTop (𝓝 (0 : ℝ))) :
    ∃ B : ℕ → ℕ, SlowUniform E B := by
  unfold SlowUniform
  apply EXISTS_SLOW_STAGE_SCHEDULE
    (fun k X => ∀ i : ℕ, i ≤ k → |E i X| ≤ stageError k)
  intro k
  have hEach : ∀ i : ℕ, ∀ᶠ X : ℕ in atTop, |E i X| ≤ stageError k := by
    intro i
    obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp (h i))
      (stageError k) (stageError_pos k)
    refine eventually_atTop.2 ⟨N, fun X hX => ?_⟩
    have hh := hN X hX
    rw [Real.dist_eq, sub_zero] at hh
    exact hh.le
  exact eventually_atTop.1
    (finite_prefix_eventually (fun i X => |E i X| ≤ stageError k) hEach k)

/-- The converse uses the eventual admission of each fixed task. -/
theorem SLOW_UNIFORM_TO_POINTWISE_ZERO
    (E : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (h : SlowUniform E B) :
    ∀ i : ℕ, Tendsto (E i) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨_,hB,_,hUniform⟩ := h
  intro i
  have hError := stageError_tendsto_zero.comp hB
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp hError) ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hB) i)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hUniform
  refine ⟨max N (max K R), fun X hX => ?_⟩
  have hi := hK X ((le_max_left K R).trans ((le_max_right _ _).trans hX))
  have hU := hN X ((le_max_left _ _).trans hX) X le_rfl i hi
  have he := hR X ((le_max_right K R).trans ((le_max_right _ _).trans hX))
  change dist (stageError (B X)) 0 < ε at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stageError_pos _).le] at he
  rw [Real.dist_eq, sub_zero]
  exact hU.trans_lt he

theorem POINTWISE_ZERO_IFF_SLOW_UNIFORM (E : ℕ → ℕ → ℝ) :
    (∀ i : ℕ, Tendsto (E i) atTop (𝓝 (0 : ℝ))) ↔
      ∃ B : ℕ → ℕ, SlowUniform E B :=
  ⟨POINTWISE_ZERO_TO_SLOW_UNIFORM E,
    fun ⟨B,hB⟩ => SLOW_UNIFORM_TO_POINTWISE_ZERO E B hB⟩

#print axioms slowBudget_cofinal
#print axioms EXISTS_SLOW_STAGE_SCHEDULE
#print axioms POINTWISE_ZERO_IFF_SLOW_UNIFORM

end MasterPackage.SlowUniformDiagonal
