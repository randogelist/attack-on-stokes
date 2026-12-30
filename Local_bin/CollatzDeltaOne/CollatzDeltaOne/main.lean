import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Window
import CollatzDeltaOne.Spine.Witness

/-!
PreFix r2. The density limit has a proposed proof without arithmetic
premises. Strict positivity and the explicit bound still require the
two hypotheses visible in main. This file contains no worker results.
-/
namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false


theorem of_cofinal_weight (hw : CofinalWeight) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  of_shell_and_weight shell_mix hw

theorem main (hr : RowBound) (hc : RankComparison) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  of_cofinal_weight (cofinal hr hc)

theorem of_window (hw : WindowCount) (hc : RankComparison) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  main (row_of_window hw) hc

theorem positive (hr : RowBound) (hc : RankComparison) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  forget_bound (main hr hc)

theorem ordinary_witnesses (hr : RowBound) (hc : RankComparison) : WitnessBound :=
  finite_witness (main hr hc)

end CollatzDeltaOne
