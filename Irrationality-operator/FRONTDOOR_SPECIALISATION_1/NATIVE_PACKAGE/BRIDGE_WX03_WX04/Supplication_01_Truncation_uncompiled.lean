import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FIXED_PRIME_SCALING_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX02_WX03.SUB_PACKAGE_MAIN
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
WX03 supplication_01: fixed-prime truncation, positivity, and cofinality.

Moved from the existing derived bridge without changing its proof bodies
or declaration names. Prepared source; not Lean-verified.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- Choose truncation index h₀(p) + n + 2 from the WX02 threshold.
The WX03 record stores the h-index; the corresponding paper degree cutoff is K = 7 * fixedPrimeTruncation. -/
noncomputable def fixedPrimeTruncation
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) : ℕ :=
  Classical.choose (W2.rank_lower p) + n + 2

theorem fixedPrimeTruncation_pos
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    0 < fixedPrimeTruncation P W1 W2 p n := by
  unfold fixedPrimeTruncation
  omega

theorem fixedPrimeTruncation_tendsto
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    Tendsto (fixedPrimeTruncation P W1 W2 p) atTop atTop := by
  have hstrict : StrictMono (fixedPrimeTruncation P W1 W2 p) := by
    intro m n hmn
    unfold fixedPrimeTruncation
    omega
  exact hstrict.tendsto_atTop

end NumberTheory.FrontdoorSpecialisation1
