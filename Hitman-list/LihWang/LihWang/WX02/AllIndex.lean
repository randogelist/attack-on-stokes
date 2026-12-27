import LihWang.WX02.SixIndex
import LihWang.WX02.ClosedTables

/-! No claim that the comparison holds for every positive doubly stochastic matrix. -/
namespace LihWang.WX02

theorem all_orders_iff :
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, DS A → HalfChord A) ↔
      ResidualQuarter := by
  constructor
  · intro h
    exact high_orders_iff.mp (fun n hn => h n (by omega))
  · intro h n hn A hA
    by_cases h7 : 7 ≤ n
    · exact high_orders_iff.mpr h n h7 A hA
    · exact through_six A hn (by omega) hA

theorem main_quarter_only {n : ℕ} (hc : ResidualQuarter)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_reduced smallIdentities hc A hn hA α hl hu

#check smallInputs
#check SixReplay.tableIdentities
#check comparisonInputs_iff_quarter
#check all_orders_iff
#check main_quarter_only

end LihWang.WX02
