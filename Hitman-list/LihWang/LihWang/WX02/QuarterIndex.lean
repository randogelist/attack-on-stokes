import LihWang.WX02.Obligations
import LihWang.WX02.Spine.Quarter
import LihWang.WX02.Spine.SmallReduction
import LihWang.WX02.Spine.TableTests

namespace LihWang.WX02
open SixReplay SixReplay.Reduction

#check comparisonInputs_iff_quarter
#check permanent_uniform_lower
#check critical_count
#check SmallReplay.Certificates.inputs
#check allControls

set_option maxHeartbeats 60000000 in
theorem finite_node_sample : book.nodeOK 1 349 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem moment_node_sample : book.nodeOK 3 263 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem generator_sample : genOK 3 0 = true := by decide +kernel

theorem main_quarter {n : ℕ} (s : SmallReplay.Certificates)
    (T : SixReplay.TableIdentities) (hc : ResidualQuarter)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_tables s.inputs T (comparisonInputs_iff_quarter.mpr hc) A hn hA α hl hu

end LihWang.WX02
