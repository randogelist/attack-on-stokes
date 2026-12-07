import AttackOnCollatz.TwoModNineCapture
import FrontierSuper.FirstReturnEquivalence27

/-!
# Exact first-return formulation of shortcut Collatz

The forward direction uses the least shortcut stopping time as a ranking.  The
reverse direction uses the internally derived bad-orbit capture theorem:
every positive orbit visits `2 mod 9`, and every bad visit at `2` or `11 mod
27` enters the certified interior excursion and hence reaches `20 mod 27`.

Thus the root shortcut Collatz statement is equivalent to well-foundedness of
the first-return relation on `20 mod 27`.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Root shortcut Collatz implies the corresponding `FrontierSuper` shortcut
statement. -/
theorem frontierShortcutCollatz_of_collatzConjecture
    (h : CollatzConjecture) : FrontierSuper.ShortcutCollatz := by
  intro n hn
  exact (reachesOne_iff_frontier n).1 (h n hn)

/-- Exact reduced formulation of the root shortcut Collatz conjecture. -/
theorem COLLATZ_IFF_WELLFOUNDED_FIRST_RETURN_27 :
    CollatzConjecture ↔ WellFounded FrontierSuper.FirstReturn27 := by
  constructor
  · intro h
    exact FrontierSuper.firstReturnWellFounded27_of_shortcutCollatz
      (frontierShortcutCollatz_of_collatzConjecture h)
  · exact WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY

end AttackOnCollatz
