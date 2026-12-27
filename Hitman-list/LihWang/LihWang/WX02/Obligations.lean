import LihWang.WX02.CrossIndex
import LihWang.WX02.Spine.Comparison
import LihWang.WX02.Spine.SmallReplay
import LihWang.WX02.Spine.TableReduction
import LihWang.WX02.Spine.TableControl

/-! The two finite replay obligations and the remaining signed inequality. -/
namespace LihWang.WX02

#check SmallReplay.inputs
#check SixReplay.tables_of_replay
#check SixReplay.Reduction.Book.sound
#check positive_extraction
#check comparisonInputs_iff_residual

theorem main_obligations {n : ℕ} (s : SmallReplay.Identities)
    (T : SixReplay.TableIdentities) (hc : ResidualChord)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_tables (SmallReplay.inputs s) T (comparisonInputs_iff_residual.mpr hc) A hn hA α hl hu

end LihWang.WX02
