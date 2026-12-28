import CollatzNaturalClock.main
import BrutalChain

namespace CollatzNaturalClock.Project

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem map_eq : step = CollatzBrutalChain.C := rfl

theorem iterate_eq (n j : ℕ) :
    ord n j = CollatzBrutalChain.iterate CollatzBrutalChain.C j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (ord n) (Nat.add_comm j 1)).trans
      ((ord_add n 1 j).trans (ih (step n)))

theorem project_pass (n t : ℕ) :
    Pass n t ↔
      (CollatzBrutalChain.iterate CollatzBrutalChain.C t n = 1 ∧
        ∀ j : ℕ, j < t → CollatzBrutalChain.iterate CollatzBrutalChain.C j n ≠ 1) ∧
      ∀ j : ℕ, 0 < j → j ≤ t →
        4^j * (CollatzBrutalChain.iterate CollatzBrutalChain.C j n)^3 < 3^j * n^3 := by
  simp only [Pass, First, iterate_eq]

end CollatzNaturalClock.Project
