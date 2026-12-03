import SingularClosure.DescendingSelection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory Filter
open scoped Topology

namespace SingularClosure

/-- A full-measure predicate on a positive initial interval admits strictly
decreasing positive times converging to the initial time. -/
theorem exists_strictAnti_admissible_times
    {T : ℝ} (hT : 0 < T) (P : ℝ → Prop)
    (hP : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), P s) :
    ∃ ε : ℕ → ℝ, (∀ n, ε n ∈ Ioc (0 : ℝ) T ∧ P (ε n)) ∧
      StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) := by
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let level (n : ℕ) (s : ℝ) := s ∈ Ioc (0 : ℝ) T ∧ P s ∧ s ≤ radius n
  have pick (n : ℕ) {cap : ℝ} (positive : 0 < cap) (bounded : cap ≤ T) :
      ∃ s, level n s ∧ s < cap := by
    let upper := min cap (radius n)
    have hupper : 0 < upper :=
      lt_min positive (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
    have inside : Ioo (0 : ℝ) upper ⊆ Ioc (0 : ℝ) T :=
      fun _ hs => ⟨hs.1, hs.2.le.trans ((min_le_left _ _).trans bounded)⟩
    have mass : volume (Ioo (0 : ℝ) upper) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hupper).ne'
    obtain ⟨s, hs, admissible⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae mass
      (ae_restrict_of_ae_restrict_of_subset inside hP)
    exact ⟨s, ⟨inside hs, admissible, hs.2.le.trans (min_le_right _ _)⟩,
      hs.2.trans_le (min_le_left _ _)⟩
  obtain ⟨first, hfirst, _⟩ := pick 0 hT le_rfl
  obtain ⟨ε, hε, descending⟩ := DescendingSelection.exists_sequence level (· < ·)
    ⟨first, hfirst⟩ (fun n t ht => pick (n + 1) ht.1.1 ht.1.2)
  exact ⟨ε, fun n => ⟨(hε n).1, (hε n).2.1⟩, strictAnti_nat_of_succ_lt descending,
    squeeze_zero (fun n => (hε n).1.1.le) (fun n => (hε n).2.2)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Every predicate holding almost everywhere on the initial interval admits
positive admissible times converging to zero. -/
theorem CRITICAL_ADMISSIBLE_TIMES_TENDSTO_ZERO
    {T : ℝ} (hT : 0 < T) (P : ℝ → Prop)
    (hP : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), P s) :
    ∃ ε : ℕ → ℝ, (∀ n, ε n ∈ Ioc (0 : ℝ) T ∧ P (ε n)) ∧
      Tendsto ε atTop (𝓝 0) := by
  obtain ⟨ε, admissible, _, converges⟩ := exists_strictAnti_admissible_times hT P hP
  exact ⟨ε, admissible, converges⟩

end SingularClosure
