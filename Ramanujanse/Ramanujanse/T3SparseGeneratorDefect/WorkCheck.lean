import Ramanujanse.T3SparseGeneratorDefect.main
import Ramanujanse.Spine.TJTerminalClock

/-! Optional attachment to the existing unit-viscosity terminal secant theorem. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace T3SparseGeneratorDefect

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [TopologicalSpace X]

theorem TERMINAL_SECANT_SPARSE_OBSTRUCTION (D : Model H X 1) (G : Geometry D)
    (P : Forward D) (N : NativeReadout D)
    (ht : ∃ δ : ℝ, Ramanujanse.TerminalSecantGap δ) : Obstruction D :=
  SCB_SPARSE_OBSTRUCTION D G P N
    (Ramanujanse.TJ_UNIT_STOPPED_IFF_POSITIVE_SECANT.mpr ht)

#check @SCB_SPARSE_DEFECT_ONE
#check @SCB_BAD_REGULAR_PROBE
#check @SCB_NULL_PROBE_OBSTRUCTION
#check @T3_SPARSE_GENERATOR_IFF_NSE_B
#check @T3_SPARSE_DEFECT_NSE_B
#check @T3_SPARSE_DEFECT_ATTAINED
#check @TERMINAL_SECANT_SPARSE_OBSTRUCTION

end T3SparseGeneratorDefect

end
