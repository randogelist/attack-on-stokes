import Mathlib

namespace OZDI

/-- Abstract minimal-degree obstruction: any nonzero lower-degree
    polynomial must have nonzero evaluation. -/
theorem minimal_witness_lower {A B : Type*} [Zero A] [Zero B]
    (degree : A → ℕ) (eval : A → B) (p q : A)
    (hmin : ∀ r : A, r ≠ 0 → eval r = 0 → degree p ≤ degree r)
    (hq : q ≠ 0) (hlt : degree q < degree p) : eval q ≠ 0 := by
  intro hz
  exact (not_lt_of_ge (hmin q hq hz)) hlt

end OZDI
